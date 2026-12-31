import Yuta.Surface.Partition
import Yuta.Ownership.Observation
import Yuta.Surface.Resolve

/-! Filling holes. A module that uses a Spec is checked with that Spec's holes
unknown, so it cannot depend on what fills them. Linking puts its declarations
after those that fill them. Only the types of what fills a hole are compared
(`Yuta.Admission.linkAll`). The rest of this file finds what fills each hole and
keeps the names of the source. -/
namespace Surface
open Yuta.Term Yuta.Term.Expr

section
/- The cached dependent context is exactly empty when every entry has
a body. No second scan of the declaration list is needed at run time. -/
open Yuta.Admission
theorem whole_iff_empty {xs : List Yuta.Admission.Item} :
    Whole xs ↔ (scope xs).ctx = [] := by
  refine ⟨wholeCtx,?_⟩
  induction xs with
  | nil => intro _ i h; cases h
  | cons i xs ih =>
    intro h
    cases e : i.body with
    | none => simp [scope, Scope.add, e, Scope.bind] at h
    | some t =>
      simp only [scope, Scope.add, e] at h
      intro j hj
      rcases List.mem_cons.mp hj with rfl | mem
      · simp [e]
      · exact ih h j mem

def Kernel.isClosed (d : Kernel) := d.module.scope.ctx.isEmpty

theorem Kernel.isClosed_iff (d : Kernel) :
    d.isClosed = true ↔ Yuta.Admission.Whole d.module.items := by
  simp [isClosed,d.module.eq,whole_iff_empty]
end

/-- An unknown-argument check must be reread with its own source scope. -/
abbrev Trial := List String × World

/-- Generic premises are established before the substitutions. They
survive even if the interface itself is omitted by skip_iff. -/
def World.withGenerics (w : World) (ts : List Trial) : World :=
  {w with history := ts.map (fun (scope,src) => .generic scope src) ++ w.history}

@[simp] theorem World.withGenerics_substitutions (w : World) (ts : List Trial) :
    (w.withGenerics ts).substitutions = w.substitutions := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (w.withGenerics ts).substitutions = _
    exact ih

@[simp] theorem World.withGenerics_generics (w : World) (ts : List Trial) :
    (w.withGenerics ts).generics = ts ++ w.generics := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change t :: (w.withGenerics ts).generics = t :: (ts ++ w.generics)
    rw [ih]

/-- Generic checking extends the type context with fresh, qualified
variables. Read the owner of the last one, never a concrete specialization. -/
def World.genericKey? (w : World) : Option String := do
  let (x,d,scope) ← w.types.getLast?
  guard (scope.isEmpty && d.ctors.isNone && x.endsWith ("." ++ d.name))
  return (x.dropEnd (d.name.length + 1)).toString

/-- Forget a label only if its reconstruction agrees with the checker. -/
def retainTrials (ms : List Spec) (ts : List (String × World)) : Err (List Trial) :=
  let names := ms.map Spec.name
  if ts.all (fun (k,w) => w.genericKey? == some k) then
    .ok (ts.map fun (_,w) => (names,w))
  else .error "missing generic type context"

theorem retainTrials_exact {ms ts kept} (h : retainTrials ms ts = .ok kept) :
    kept.map (fun (_,w) => (w.genericKey?,w)) = ts.map (fun (k,w) => (some k,w)) := by
  simp only [retainTrials] at h
  split at h
  · rename_i good
    cases h
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨k,w⟩ mem
    have eq : w.genericKey? = some k := eq_of_beq (List.all_eq_true.mp good _ mem)
    simp [eq]
  · cases h

/-- Subtract declarations supplied by a sequence of extensions. -/
def remainingItems (ms : List Spec) (s : String) (xs : List Item) :=
  xs.filter fun i => (fillersOf ms s i.name).isEmpty

theorem remainingItems_append (a b : List Spec) (s : String) (xs : List Item) :
    remainingItems (a ++ b) s xs = remainingItems b s (remainingItems a s xs) := by
  have empty (x y : List Spec) : (x ++ y).isEmpty = (y.isEmpty && x.isEmpty) := by
    cases x <;> simp
  simp [remainingItems, fillersOf, List.filter_append, List.filter_filter, empty]

def residual (ms : List Spec) (m : Spec) :=
  remainingItems ms m.name (m.items.filter isHole)

def openHoles (ms : List Spec) : List (Pos × String) :=
  ms.flatMap fun m => (residual ms m).map fun i => (i.pos,s!"{m.name}.{i.name}")

/-- The same dependency order applies to contexts before and after checking. -/
def orderContexts {α : Type} (target : α → Option String) (input : α → List Spec)
    (specs : List String) : Nat → List α → List α → Err (List α)
  | 0,_,_ => throw "linking did not finish"
  | _,[],done => return done.reverse
  | n+1,todo,done => do
    let ready := fun p => (input p).all fun m =>
      m.of.isSome || target p == some m.name || !specs.contains m.name ||
        done.any fun q => target q == some m.name
    let some p := todo.find? ready | throw "Specs are filled in a circle"
    orderContexts target input specs n (todo.filter fun q => target q != target p) (p::done)

def order := orderContexts (α := Option String × List Spec × World) Prod.fst (·.2.1)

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

/-- Extract the actual substitution after specialization and name resolution. -/
theorem linkAll_kernel {w i : World} {l : Linking} (made : linkAll w i = .ok l) :
    ∃ d : Kernel, d.link w.env.kernel l.fills l.names.name l.names.act = some l.out.env.kernel := by
  unfold linkAll at made
  split at made
  · obtain ⟨_,h⟩ := afterOk made
    dsimp only at h
    split at h
    · rename_i _ linked
      cases h
      exact ⟨_,linked⟩
    · obtain ⟨_,fail⟩ := afterOk h
      cases fail
  · cases made

theorem linkAllConflict {w i : World} {l : Linking} (bad : w.env.kernel.ProvesEmpty)
    (made : linkAll w i = .ok l) : ¬ Yuta.Admission.Whole l.out.env.kernel.module.items := by
  obtain ⟨_,h⟩ := linkAll_kernel made
  exact Kernel.linkConflict bad h

#print axioms linkAllConflict

/-- Elaborate the fillers `fill` of a Spec, which see the modules `ms`. `rest`
is the world of the modules that fill nothing. -/
def checkFillers (ms fill : List Spec) (spec : String) (rest : World) (diagnose := false) : Steps (World × List (String × World)) := do
  let w ← load ms (ms.filterMap fun m => m.of.map (·,m.name)) true diagnose
  let within := fun (ms : List Spec) (k : String) => ms.any fun m => k.startsWith (m.name ++ ".")
  -- With something still to write, nothing can be taken: it may be needed.
  if !rest.failed.isEmpty || rest.holes.any fun h => !(h.kind matches .assumed) then return ← checkAll w
  let w ← w.beside rest
  let (w,trials) ← checkAll w (within (fill ++ ms.filter (·.name == spec)))
  let alone := fun (w : World) => {w with rest := none, made := {}, taken := {}}
  return (alone w,(trials.filter (within fill ·.1)).map fun (k,w) => (k,alone w))

/-- Source scopes in discovery order, before any bodies are checked. -/
def sourceScopes (all : List Spec) :=
  let groups := (all.filterMap Spec.of).eraseDups.map fun target =>
    let fill := all.filter (·.of == some target)
    (target,fill,beside all fill)
  (groups,all.filter (·.of.isNone))

abbrev FillerScope := String × List Spec × List Spec

/-- Each filler group sees only its imports and the common open context.
Its result can be produced without seeing any other group's result. -/
def checkScope (all : List Spec) (diagnose : Bool) (base : World) (scope : FillerScope) :
    Steps ((Option String × List Spec × World) × List Trial) := do
    let (spec,fill,ms) := scope
    -- Users may copy and drop a value of an open `data`, so a resource cannot fill it.
    for hole in (all.filter (·.name == spec)).flatMap (·.items) do
      let .data h := hole | continue
      for item in fill.flatMap (·.items) do
        let .data d := item | continue
        if h.ctors.isNone && h.name == d.name && h.info && !d.info then
          fail d.pos s!"{spec} says data {d.name}, so a type of resources cannot fill it"
    let (w,trials) ← checkFillers ms fill spec base diagnose
    return ((some spec,ms,w),← retainTrials ms trials)

def splittingBy (p : Partition FillerScope) (all : List Spec) (diagnose : Bool) :
    Steps (List (Option String × List Spec × World) × List Trial) := do
  let (groups,others) := sourceScopes all
  -- Modules that fill nothing are checked once, with every hole unknown.
  let rest ← if others.isEmpty then pure none else do
    let (w,trials) ← checkAll (← load others [] true diagnose)
    pure (some (w,trials))
  let results ← Steps.blocks (checkScope all diagnose ((rest.map Prod.fst).getD {})) (p groups).val
  let out := results.map Prod.fst
  let checks := results.flatMap Prod.snd
  if let some (w,trials) := rest then
    return (out ++ [(none,others,w)],checks ++ (← retainTrials others trials))
  return (out,checks)

def splitting (all : List Spec) (diagnose := false) := splittingBy .whole all diagnose

theorem splitting_independent (p : Partition FillerScope) :
    splittingBy p = splittingBy .whole := by
  funext all diagnose
  simp only [splittingBy,Steps.partition_eq]

def splitParts (all : List Spec) (diagnose := false) : Err (List (Option String × List Spec × World)) :=
  (splitting all diagnose).last.map Prod.fst

/-- Match the kernel order. A type assumption keeps its kernel slot,
a term assumption follows the substitution, and definitions introduce slots. -/
def World.destinations (w : World) (names : Renaming) : List (Option String) :=
  w.env.log.filterMap fun (i,_) => match i with
    | .data k _ true .. => some (some k)
    | .data _ _ false .. => none
    | .const k _ none => some (names.consts.get? k)
    | .const _ _ (some _) => some none

/-- Substitute into an open derivation. Source grouping is needed only
by the caller recording locations for rereading. -/
def World.substitute (out w : World) (applyCtx : World → World → Err Linking := linkAll) : Err Linking := do
  let out := {out.learn w with
    types := out.types ++ w.types.filter fun (k,_) => !out.types.any (·.1 == k)
    fillers := (out.fillers ++ w.fillers).eraseDups
    base := match out.base,w.base with
      | some a,some b => some {a with
          types := a.types ++ b.types.filter fun (k,_) => !a.types.any (·.1 == k)
          fns := a.fns ++ b.fns.filter fun (k,_) => !a.fns.any (·.1 == k)}
      | a,b => a.or b}
  let l ← applyCtx w out
  if l.fills != w.destinations l.names then throw "inconsistent substitution destinations"
  let out := l.out
  let names := l.names
  -- A part leaves alone what it does not use of the other modules.
  let made := (w.fns.filter fun (k,_) => names.consts.getD k k == k).map fun (k,e) => (k,names.entry out e)
  let isDone := fun (e : FnEntry) => e.state matches .done _
  let done := out.fns.filter (isDone ·.2)
  let done := done ++ made.filter fun (k,e) => isDone e && !done.any (·.1 == k)
  let fns := out.fns ++ made.filter fun (k,_) => !out.fns.any (·.1 == k)
  let shapes := w.shapes.map (names.shape out)
  return {l with out := {out with
    fns := (fns.filter fun (k,_) => !done.any (·.1 == k)) ++ done
    shapes := out.shapes ++ shapes.filter fun f => !out.shapes.any (·.key == f.key)}}

/-- An interface already supplied by a substitution need not be appended
again. Its generic checks are retained independently of this decision. -/
def contributes (targets : List String) (target : Option String) (ms : List Spec) :=
  target.isSome || ms.any fun m => !targets.contains m.name

theorem skip_iff (targets : List String) (target : Option String) (ms : List Spec) :
    contributes targets target ms = false ↔
      target = none ∧ ∀ m ∈ ms, m.name ∈ targets := by
  simp [contributes, List.any_eq_false]

/-- Apply the selected substitutions in order. The accumulator holds the
source scopes and the action actually returned by each successful step. -/
def World.compose (out : World)
    (steps : List (DerivationStep World)) :
    List (Option String × List Spec × World) → Err World
  | [] => .ok {out with history := steps.reverse}
  | (target,ms,w)::rest =>
    match out.substitute w with
    | .error e => .error e
    | .ok l => l.out.compose (.subst target ms w l.names :: steps) rest

def link (parts : List (Option String × List Spec × World)) : Err World :=
  let specs := parts.filterMap Prod.fst
  match specs.find? fun s => specs.count s > 1 with
  | some s => .error s!"{s} is filled twice, by two parts"
  | none => World.compose {} [] (parts.filter fun (target,ms,_) => contributes specs target ms)

/-- Only assumptions outside the selected specification are delegated. -/
def owes (target : Option String) (w : World) : List Hole :=
  Requirements.remaining (Requirements.delegated fun key =>
    !(target.any fun s => key.startsWith (s ++ "."))) w.holes

/-- What is wrong in modules that were read to the end. -/
structure Refused where
  /-- Declarations that no hole could mend, with the reason. -/
  failed : List String
  /-- The holes that were left for what is wrong, and for what needs it. -/
  faults : List (World × Hole)

/-- Check modules with every filler in its place, for programs that work with
the contents of several parts at once. Whatever is still open is reported. -/
def allAtOnce (all : List Spec) : Err World := do
  let (w,trials) ← (checkAll (← load all (all.filterMap fun m => m.of.map (·,m.name)) true)).last
  return w.withGenerics (← retainTrials all trials)

/-- Open programs retain exactly the assumptions named by the residual.
A missing body in a supplied definition cannot be discharged here. -/
def outstanding (ms : List Spec) (hs : List Hole) :=
  Requirements.remaining (Requirements.delegated fun k => (openHoles ms).any (·.2 == k)) hs

theorem outstanding_iff (ms : List Spec) (hs : List Hole) :
    outstanding ms hs = [] ↔ ∀ h ∈ hs, h.kind = .assumed ∧
      (openHoles ms).any (·.2 == h.key) = true :=
  Requirements.discharged _ _

/-- Check open scopes before combining them, even when linking a partial program. -/
def assessingBy (p : Partition FillerScope) (all : List Spec) (diagnose : Bool) : Steps (Except Refused World) := do
  let all := oneName all
  let (parts,trials) ← splittingBy p all diagnose
  let specs := parts.filterMap Prod.fst
  let holes := openHoles all
  let parts ← order specs (parts.length+1) parts []
  let owed := parts.flatMap fun (target,_,w) => owes target w
  let failed := (parts.flatMap fun (_,_,w) => w.failed).eraseDups
  if owed.any (·.kind matches .wrong _) || !failed.isEmpty then
    return .error ⟨failed,parts.flatMap fun (target,_,w) => (owes target w).map (w,·)⟩
  if specs.isEmpty then
    let some (target,_,w) := parts.head? | (throw "no modules" : Err _)
    return .ok {w.withGenerics trials with holes := owes target w}
  if let some (_,_,w) := parts.head? then
    let left := outstanding all owed
    unless left.isEmpty do return .ok {w.withGenerics trials with holes := left}
  if !holes.isEmpty then
    if let some (_,ms,w) := parts.find? (·.1.isSome) then
      if specs.length == 1 && ms.length == all.length then
        return .ok {w.withGenerics trials with holes := []}
    -- The separate checks above prevent a client from depending on a
    -- hidden definition. Rebuild the joint open context before rereading.
    let b ← allAtOnce all
    return .ok {b.withGenerics trials with holes := outstanding all b.holes}
  let w ← link parts
  return .ok {w.withGenerics trials with fillers := all.filterMap fun m => m.of.map (·,m.name)}

def assessing := assessingBy .whole

def buildBy (p : Partition FillerScope) (all : List Spec) : Err World := do
  match ← (assessingBy p all false).last with
  | .ok b => return b
  | .error _ => throw "refused"

def build : List Spec → Err World := buildBy .whole

theorem build_independent (p : Partition FillerScope) : buildBy p = build := by
  funext all
  simp only [build,buildBy,assessingBy,splitting_independent p]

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

/-- One checked observation. An open context needs neutral values, while
a closed one runs the functions produced by checking. Both project
the scoped normal form (Kernel.runView_safe). -/
@[inline] def Kernel.runViewUsing (d : Kernel)
    (observe : ∀ {t}, d.Call t → Yuta.Admission.Whole d.module.items → E Yuta.Observation.View)
    (t ty : Expr) (refused : Unit → String) : E Yuta.Observation.View :=
  if whole : d.isClosed then
    match d.compileCall t ty with
    | none => .error (refused ())
    | some c => observe c (d.isClosed_iff.mp whole)
  else
    match d.checkedScope t ty with
    | none => .error (refused ())
    | some x => compute x >>= fun answer =>
      (Yuta.Observation.payload d.families limit answer).mapError fun why => (d.blocked answer).getD why

def Kernel.runView (d : Kernel) (t ty : Expr) (refused : Unit → String) :=
  d.runViewUsing (fun c whole => AutoRegion.Joint.Closure.IssuedRun.observeOwned c whole limit)
    t ty refused

/-- The checked result type retains the surface name of each instance and
the live sides of a pair. Only inspect the outer type constructors: indices
can mention earlier fields, including ones that have been erased. -/
def World.readView (w : World) (ty : Expr) (v : Yuta.Observation.View) : Option Expr :=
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

/-- The CLI already has syntax from checking names. For string callers,
parse at the original point so arity and type errors retain their order. -/
@[inline] def World.prepareRun {α : Type} (w : World) (key : String) (inputs : List α)
    (read : α → Err Syn) : Err (World × List String × Expr × Expr) := do
  let w := w.core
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
    let (x,w') ← {world with shorts := {}}.step (do full (← check {mods := e.scope} (← read src) a))
    world := w'
    call := .app call x
    ty := subst [x] t
  if let some why := world.telling "the input" call then throw why
  return (world, e.scope, call, ty)

@[inline] def World.runUsing {α : Type} (w : World)
    (observe : Kernel → Expr → Expr → (Unit → String) → E Yuta.Observation.View)
    (key : String) (inputs : List α) (read : α → Err Syn) : Err String := do
  let (world, scope, call, ty) ← w.prepareRun key inputs read
  let env := world.env
  let refused := fun _ : Unit => (Refusal.kernel "the input" (env.reason ty call)).show
  -- What fills a type hole stays hidden in the output as well.
  let printer := {world with readers := some scope, shapes := []}
  let d := env.kernel
  let view ← observe d call ty refused
  let some result := world.readView ty view | throw "the result does not match its declared type"
  return printer.print [] result

def World.runWith {α : Type} (w : World) (key : String) (inputs : List α) (read : α → Err Syn) :=
  w.runUsing Kernel.runView key inputs read

def World.run (w : World) (key : String) (inputs : List String) : Err String :=
  w.runWith key inputs parseTerm

/-- Replay metadata cannot affect an observed result, including errors. -/
theorem World.run_core (w : World) (key : String) (inputs : List String) :
    w.core.run key inputs = w.run key inputs := rfl

end Surface
