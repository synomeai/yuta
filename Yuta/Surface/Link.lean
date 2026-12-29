import Yuta.Surface.LinkIndex
import Yuta.Surface.Load
import Yuta.Surface.Observation
import Yuta.Surface.Resolve

/-! Filling holes. A module that uses a Spec is checked with that Spec's holes
unknown, so it cannot depend on what fills them. Linking puts its declarations
after those that fill them. Only the types of what fills a hole are compared
(`OneContext.linkAll`). The rest of this file finds what fills each hole and
keeps the names of the source. -/
namespace Surface
open UK2 UK2.Expr

/-- Modules checked together: the fillers of one Spec, or everything that
fills nothing. -/
structure Part where
  spec : Option String
  modules : List Module
  world : World
  /-- Functions with type parameters, each checked at unknown types. -/
  trials : List (String × World) := []
  /-- False when other parts have everything in this one already. -/
  adds : Bool := true

def openHoles (ms : List Module) : List (Pos × String) :=
  ms.flatMap fun m => (m.items.filter fun
    | .data d => d.ctors.isNone
    | .fn d => d.body.isNone
    | _ => false).filterMap fun i =>
      if !(fillersOf ms m.name i.name).isEmpty then none
      else some (i.pos,s!"{m.name}.{i.name}")

/-- Specs whose fillers must be in place before this part. -/
def Part.needs (p : Part) : List String :=
  p.modules.filterMap fun m => if m.role == .spec && some m.name != p.spec then some m.name else none

def order (specs : List String) : Nat → List Part → List Part → Err (List Part)
  | 0,_,_ => throw "linking did not finish"
  | _,[],done => return done.reverse
  | n+1,todo,done => do
    let ready := fun p : Part => p.needs.all fun s =>
      !specs.contains s || done.any (·.spec == some s)
    let some p := todo.find? ready | throw "Specs are filled in a circle"
    order specs n (todo.filter fun q => q.spec != p.spec) (p::done)

/-- A part, with what its names became. -/
structure Placed where
  part : Part
  names : Renaming := {}
  /-- For each entry of the part, newest first, the name that fills it. -/
  fills : List (Option String) := []

/-- Link the declarations of the part `w`, oldest first. -/
def linkAll (w out : World) : Err Linking := do
  let made := w.env.log.reverse.map (·.1)
  let some kernel := out.env.kernel.adopt ⟨_,w.env.kernel.log⟩ | throw "the parts do not have the same types"
  let out := {out with env := {out.env with kernel}}
  let step : Linking → Made → Except Refusal Linking := fun l i => match i with
    | .data k share hole f _ => linkType w ⟨check,synth,demand⟩ l k share hole f
    | .const k b body => linkTerm w ⟨check,synth,demand⟩ l k b body
  let l ← (made.foldlM step {out}).mapError Refusal.show
  let d := l.out.env.kernel
  if let some kernel := d.link w.env.kernel l.fills l.names.name l.names.act then
    return {l with out := {l.out with env := {l.out.env with kernel}}}
  -- A type of the part may be one family with what fills a hole in it. The part
  -- was checked with a type of its own there.
  let joined := (w.insts.find? fun i => i.sort.isEmpty && !i.opaque_ &&
    l.out.insts.any fun j => j.ref == fillRef l.out i.ref && !j.sort.isEmpty).map fun i =>
      s!"; what fills a hole of {i.ref.show false} refers back to {i.ref.show false}, and a module that was checked with that hole open cannot take its values yet"
  -- Find the hole again, to name it.
  for i in made do
    if let .const k b none := i then
      let some g := l.out.env.globals.find? (·.name == l.names.name k) | continue
      unless (same (l.placed g.binding.ty) (l.placed b.ty)).isOk do throw s!"{g.name} does not have the type of {k}{joined.getD ""}"
  throw s!"the parts do not fit together{joined.getD ""}"

private theorem afterOk {α β} {x : Err α} {k : α → Err β} {b}
    (h : (x >>= k) = .ok b) : ∃ a, k a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a,h⟩

/-- A successful surface link uses the same kernel link, even if preparing
the implementation introduced new entries or specialized generic functions. -/
theorem linkAllConflict {w i : World} {l : Linking} (bad : w.env.kernel.ProvesEmpty)
    (made : linkAll w i = .ok l) : ¬ OneContext.Whole l.out.env.kernel.module.items := by
  unfold linkAll at made
  split at made
  · obtain ⟨_,h⟩ := afterOk made
    dsimp only at h
    split at h
    · rename_i _ linked
      cases h
      exact Kernel.linkConflict bad linked
    · obtain ⟨_,fail⟩ := afterOk h
      cases fail
  · cases made

#print axioms linkAllConflict

/-- Elaborate the fillers `fill` of a Spec, which see the modules `ms`. `rest`
is the world of the modules that fill nothing. -/
def checkFillers (ms fill : List Module) (spec : String) (rest : World) (diagnose := false) : Steps (World × List (String × World)) := do
  let w ← load ms (ms.filterMap fun m => m.of.map (·,m.name)) true diagnose
  let within := fun (ms : List Module) (k : String) => ms.any fun m => k.startsWith (m.name ++ ".")
  -- With something still to write, nothing can be taken: it may be needed.
  if !rest.failed.isEmpty || rest.holes.any fun h => !(h.kind matches .assumed) then return ← checkAll w
  let w ← w.beside rest
  let (w,trials) ← checkAll w (within (fill ++ ms.filter (·.name == spec)))
  let alone := fun (w : World) => {w with rest := none, made := {}, taken := {}}
  return (alone w,(trials.filter (within fill ·.1)).map fun (k,w) => (k,alone w))

/-- 何も埋めないモジュールは、穴を開けたまま一度だけ検査する。 -/
abbrev Basis := Option (List Module × World × List (String × World))

def checkBasis (others : List Module) (diagnose : Bool) : Steps Basis := do
  if others.isEmpty then return none
  let (w,trials) ← checkAll (← load others [] true diagnose)
  return some (others,w,trials)

/-- 一つの仕様を埋めるのに使う入力。共通の世界は別に渡す。 -/
structure FillingJob where
  spec : String
  ms : List Module
  fill : List Module
  holes : List Item

def fillingJobs (all : List Module) : List FillingJob :=
  (all.filterMap (·.of)).eraseDups.map fun spec =>
    let fill := all.filter (·.of == some spec)
    ⟨spec,beside all fill,fill,(all.filter (·.name == spec)).flatMap (·.items)⟩

def checkJob (rest : Basis) (diagnose : Bool) (job : FillingJob) : Steps Part := do
  let ⟨spec,ms,fill,_⟩ := job
  let missing := (openHoles ms).filter fun (_,x) => x.startsWith (spec ++ ".")
  if let some (p,x) := missing.find? fun (_,x) => isUpper (short x) then fail p s!"nothing fills {x}"
  -- Users may copy and drop a value of an open `data`, so a resource cannot fill it.
  for hole in job.holes do
    let .data h := hole | continue
    for item in fill.flatMap (·.items) do
      let .data d := item | continue
      if h.ctors.isNone && h.name == d.name && h.info && !d.info then
        fail d.pos s!"{spec} says data {d.name}, so a type of resources cannot fill it"
  let (w,trials) ← checkFillers ms fill spec ((rest.map (·.2.1)).getD {}) diagnose
  return ⟨some spec,ms,w,trials,true⟩

def checkJobs (rest : Basis) (diagnose : Bool) : List FillingJob → Steps (List Part)
  | [] => pure []
  | j::js => do
    let p ← checkJob rest diagnose j
    return p :: (← checkJobs rest diagnose js)

def partsOf (all : List Module) (rest : Basis) (out : List Part) : List Part :=
  let specs := (all.filterMap (·.of)).eraseDups
  let others := all.filter (·.of.isNone)
  let seen := (others.filter fun m => !specs.contains m.name).flatMap (ImportIndex.index all).get
  out ++ rest.toList.map fun (ms,w,trials) => ⟨none,ms,w,trials,!seen.isEmpty⟩

/-- Each remaining module sees itself. No need to concatenate all its imports. -/
private def gathered (all : List Module) (rest : Basis) (out : List Part) :=
  let specs := (all.filterMap (·.of)).eraseDups
  let adds := all.any fun m => m.of.isNone && !specs.contains m.name
  out ++ rest.toList.map fun (ms,w,trials) => (⟨none,ms,w,trials,adds⟩ : Part)

@[csimp] theorem partsOf_eq : @partsOf = @gathered := by
  funext all rest out
  have seen (specs : List String) :
      (!(((all.filter (·.of.isNone)).filter fun m => !specs.contains m.name).flatMap
        (ImportIndex.index all).get).isEmpty) =
        (all.any fun m => m.of.isNone && !specs.contains m.name) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem,
      List.mem_flatMap, List.mem_filter, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨_,m,⟨⟨h,a⟩,b⟩,_⟩
      exact ⟨m,h,a,b⟩
    · rintro ⟨m,h,a,b⟩
      exact ⟨m.name,m,⟨⟨h,a⟩,b⟩,(visible_iff ..).mpr
        (.start (by simp) (List.mem_map_of_mem h))⟩
  simp only [partsOf,gathered,seen]

def splitting (all : List Module) (diagnose := false) : Steps (List Part) := do
  let rest ← checkBasis (all.filter (·.of.isNone)) diagnose
  return partsOf all rest (← checkJobs rest diagnose (fillingJobs all))

def splitParts (all : List Module) (diagnose := false) : Err (List Part) := (splitting all diagnose).last

def Renaming.linkShapes (n : Renaming) (defs : List (String × UK2.Expr))
    (src dst : Thunk (List Shape)) := Thunk.mk fun _ =>
  dst.get ++ LinkIndex.fresh Shape.key Shape.key dst.get (src.get.map (n.shapeWith defs))

theorem Renaming.linkShapes_eq (n : Renaming) (w : World) (src) :
    (n.linkShapes w.defs src w.shapes).get =
    w.shapes.get ++ LinkIndex.fresh Shape.key Shape.key w.shapes.get (src.get.map (n.shape w)) := rfl

/-- Add one checked part. -/
def addPart (out : World) (p : Part) (linkAll : World → World → Err Linking := linkAll) : Err (World × Placed) := do
  let w := p.world
  let out := {out.learn w with
    typeBy := ⟨_,rfl⟩, types := Fresh.merge out.types w.types
    fillers := LinkIndex.distinct (out.fillers ++ w.fillers)
    base := match out.base,w.base with
      | some a,some b => some {a with
          typeBy := ⟨_,rfl⟩, types := Fresh.merge a.types b.types
          bySource := ⟨_,rfl⟩, fns := a.fns ++ LinkIndex.fresh Prod.fst Prod.fst a.fns b.fns}
      | a,b => a.or b}
  let {out, names, fills, ..} ← linkAll w out
  -- A part leaves alone what it does not use of the other modules.
  let made := (w.fns.filter fun (k,_) => names.consts.getD k k == k).map fun (k,e) => (k,names.entry out e)
  let isDone := fun (e : FnEntry) => e.state matches .done _
  let done := out.fns.filter (isDone ·.2)
  let done := done ++ LinkIndex.fresh Prod.fst Prod.fst done (made.filter (isDone ·.2))
  let fns := out.fns ++ LinkIndex.fresh Prod.fst Prod.fst out.fns made
  return ({out with
    bySource := ⟨_,rfl⟩, fns := LinkIndex.fresh Prod.fst Prod.fst done fns ++ done
    shapes := names.linkShapes out.defs w.shapes out.shapes},⟨p,names,fills⟩)

/-- Put the checked parts together, fillers before their users. -/
def link (parts : List Part) : Err (World × List Placed) := do
  let specs := parts.filterMap (·.spec)
  if let some s := specs.find? fun s => specs.count s > 1 then throw s!"{s} is filled twice, by two parts"
  (parts.filter (·.adds)).foldlM (fun (out,done) p => do
    let (out,q) ← addPart out p
    return (out,done ++ [q])) (({} : World),[])

/-- What the authors of a part still have to give: the holes in its bodies,
and the holes of the Spec that it set out to fill. -/
def Part.owes (p : Part) : List Hole :=
  Requirements.remaining (Requirements.delegated fun key =>
    !(p.spec.any fun s => key.startsWith (s ++ "."))) p.world.holes

/-- A checked program. `trials` still have to be read again with the source. -/
structure Built where
  world : World
  /-- The holes that the authors still have to fill. -/
  owed : List Hole := []
  trials : List (List Module × String × World) := []
  /-- The parts that were linked. Without any, `world` is all there is. -/
  parts : List Placed := []

/-- What is wrong in modules that were read to the end. -/
structure Refused where
  /-- Declarations that no hole could mend, with the reason. -/
  failed : List String
  /-- The holes that were left for what is wrong, and for what needs it. -/
  faults : List (World × Hole)

/-- 検査済みの部品を並べ、未解決の穴を調べて結合する。 -/
def assemble (all : List Module) (parts : List Part) : Steps (Except Refused Built) := do
  let specs := parts.filterMap (·.spec)
  let holes := openHoles all
  let parts ← order specs (parts.length+1) parts []
  let trials := parts.flatMap fun p => p.trials.map fun t => (p.modules,t)
  let owed := parts.flatMap Part.owes
  let failed := (parts.flatMap (·.world.failed)).eraseDups
  if owed.any (·.kind matches .wrong _) || !failed.isEmpty then
    return .error ⟨failed,parts.flatMap fun p => p.owes.map (p.world,·)⟩
  if specs.isEmpty then
    let some p := parts.head? | (throw "no modules" : Err _)
    return .ok {world := p.world, owed := p.owes, trials}
  if let some p := parts.head? then
    unless owed.isEmpty do return .ok {world := p.world, owed, trials}
  if let (p,x)::_ := holes then fail p s!"nothing fills {x}"
  let (w,placed) ← link parts
  return .ok ⟨{w with fillers := all.filterMap fun m => m.of.map (·,m.name)},[],trials,placed⟩

/-- Check every module. When nothing fills a hole anywhere, the holes stay
unknown and nothing can be run. Nothing is linked while a part is unfinished.
With `diagnose`, the modules are read on after a refusal. -/
def assessing (all : List Module) (diagnose : Bool) : Steps (Except Refused Built) := do
  let all := oneName all
  let parts ← splitting all diagnose
  assemble all parts

/-- The one builder that decides what is accepted. It stops at the first fault.
To tell the others, `assessing` reads what was refused once more. -/
def build (all : List Module) : Err Built := do
  match ← (assessing all false).last with
  | .ok b => return b
  | .error _ => throw "refused"

/-! Running. The machine and the kernel compute the same call, and must agree. -/

/-- `Γ ⊢ ?m : A`, one variable of `Γ` on each line. -/
def Hole.show (h : Hole) : String :=
  let title := match h.kind with
    | .assumed => s!"{h.pos.show}: nothing fills {h.key}"
    | .wanted => s!"{h.pos.show}: {short h.key}"
    | .waiting _ => s!"{h.pos.show}: decided after the other holes"
    -- A reason that knows its own place may name a smaller one.
    | .wrong t => match t with
      | .at_ p _ => if p.file == h.pos.file then t.show else s!"{h.pos.show}: {t.show}"
      | _ => s!"{h.pos.show}: {t.show}"
  let refused := h.kind matches .wrong _
  let budget := h.budget.filterMap fun (i,t) => match h.names[i]? with
    -- After a refusal, only the values that the source can name here.
    | some x =>
      if refused && (!h.mine.contains x || h.names.idxOf x < i) then none else
      match t,h.reused.get.lookup i with
      | .here,some r => some s!"  {r.show x}"
      | _,_ => some s!"  {x}: {t.show}"
    | none => none
  let why := match h.kind with | .waiting t => [s!"  now {t}"] | _ => []
  "\n".intercalate ([title] ++ h.known.get.map ("    " ++ ·.show) ++ [s!"  ⊢ {h.asks.get}"] ++ budget ++ why)

/-- Locate the first visible non-data value in a failed projection. A hole
can block a computation inside a field, while erased fields do not count. -/
private def Kernel.blocked (d : Kernel) (t : Expr) : Option String :=
  match t with
  | .lam .. => some "the result is a function"
  | .intro k j xs => do
    let (_,f) ← d.families.families.lookup k
    let row ← f.rows[j]?
    let reasons := xs.map fun x => fun (_ : Unit) => d.blocked x
    (row.fields.zip reasons).findSome? fun (field,why) =>
      if (field.binding k).mode.live then why () else none
  | .pack (.sigma l r _ _) x y =>
    (if l.live then d.blocked x else none) <|> (if r.live then d.blocked y else none)
  | _ => some "the result does not exist at run time"

/-- The checked result type retains the surface name of each instance and
the live sides of a pair. Only inspect the outer type constructors: indices
can mention earlier fields, including ones that have been erased. -/
private def World.readView (w : World) (ty : Expr) (v : UK25.View) : Option Expr :=
  match v with
  | .pair xs => do
    let .sigma l r a b := ty | none
    let hidden := Expr.global "_"
    match l.live, r.live, xs with
    | true, true, [x,y] => return .pack ty (← w.readView a x) (← w.readView b y)
    | true, false, [x] => return .pack ty (← w.readView a x) hidden
    | false, true, [y] => return .pack ty hidden (← w.readView b y)
    | false, false, [] => return .pack ty hidden hidden
    | _, _, _ => none
  | .node g j xs => do
    let .fam k _ := ty | none
    let need ← w.env.kernel.needs.get? k
    guard (need.name == g)
    let (_,f) ← w.env.families.lookup k
    let row ← f.rows[j]?
    let mut rest := xs.map fun x => fun t => w.readView t x
    let mut args := #[]
    for field in row.fields do
      let b := field.binding k
      if b.mode.live then
        let read::tail := rest | none
        args := args.push (← read b.ty)
        rest := tail
      else args := args.push (.global "_")
    guard rest.isEmpty
    return .intro k j args.toList

/-- For a world that nobody vouches for. A program is run by `CheckedWorld.run`. -/
def World.run (w : World) (key : String) (inputs : List String) : Err String := do
  let some (e : FnEntry) := w.fns.lookup key | throw s!"unknown function {short key}"
  let .done f := e.state | throw s!"{short key} was not checked"
  if f.law then throw s!"{short key} is a law, not a function"
  unless inputs.length == f.names.length do
    throw s!"{short key} takes {f.names.length} inputs, but {inputs.length} were given"
  let mut world := w
  let mut ty := f.ty
  let mut call := Expr.global f.key
  for src in inputs do
    let .pi _ _ a t ← compute ty | throw "arity"
    let (x,w') ← {world with shorts := {}}.step (do full (← check {mods := e.scope} (← parseTerm src) a))
    world := w'
    call := .app call x
    ty := subst [x] t
  if let some why := world.telling "the input" call then throw why
  let env := world.env
  unless env.kernel.accepts call ty do throw (Refusal.kernel "the input" (env.reason ty call)).show
  -- What fills a type hole stays hidden in the output as well.
  let printer := {world with readers := some e.scope, shapes := .pure []}
  let d := env.kernel
  -- Select the evaluator before running. Both branches produce the same
  -- kind of observation, with no term to run again during printing.
  let view ← if d.module.items.all (·.body.isSome) then do
    -- Kernel.view_safe applies to the accepted call in this final world.
    Machine.view d.families (← d.load call)
  else do
    -- Kernel.compute_safe also holds with holes. The shared normalizer
    -- leaves them as distinct free variables until a result needs them.
    let answer ← compute (d.module.scope.at_ (d.entry call))
    match UK25.payload d.families limit answer with
    | .ok v => pure v
    | .error why => throw ((d.blocked answer).getD why)
  let some result := world.readView ty view | throw "the result does not match its declared type"
  return printer.print [] result

end Surface
