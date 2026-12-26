import Surface.Check
import Surface.Machine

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

def openHoles (ms : List Module) : List (Pos × String) :=
  ms.flatMap fun m => (m.items.filter fun
    | .data d => d.ctors.isNone
    | .fn d => d.body.isNone
    | _ => false).filterMap fun i =>
      if ms.any fun n => n.of == some m.name && n.items.any (·.name == i.name) then none
      else some (i.pos,s!"{m.name}.{i.name}")

def splitParts (all : List Module) : Err (List Part) := do
  let specs := (all.filterMap (·.of)).eraseDups
  let mut out : List Part := []
  for spec in specs do
    let fill := all.filter (·.of == some spec)
    for role in [Role.impl,Role.proof] do
      if let _::m::_ := fill.filter (·.role == role) then
        fail m.pos s!"{spec} is filled twice; give one Impl and one Proof at a time"
    let seen := (fill.flatMap (visible all)).eraseDups
    let ms := all.filter fun m => seen.contains m.name
    let missing := (openHoles ms).filter fun (_,x) => x.startsWith (spec ++ ".")
    if let some (p,x) := missing.find? fun (_,x) => isUpper (short x) then fail p s!"nothing fills {x}"
    -- Users may copy and drop a value of an open `data`, so a resource cannot fill it.
    for hole in (all.filter (·.name == spec)).flatMap (·.items) do
      let .data h := hole | continue
      for item in fill.flatMap (·.items) do
        let .data d := item | continue
        if h.ctors.isNone && h.name == d.name && h.info && !d.info then
          fail d.pos s!"{spec} says data {d.name}, so a type of resources cannot fill it"
    let (w,trials) ← checkAll (← load ms (fill.map (spec,·.name)) true)
    out := out ++ [⟨some spec,ms,w,trials⟩]
  let users := all.filter fun m => m.of.isNone &&
    !(m.role == .spec && specs.contains m.name)
  unless users.isEmpty do
    let seen := (users.flatMap (visible all)).eraseDups
    let ms := all.filter fun m => seen.contains m.name
    let (w,trials) ← checkAll (← load ms [] true)
    out := out ++ [⟨none,ms,w,trials⟩]
  return out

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

/-- Follow every hole in a type, `List[Queue.Page]` to `List[Chain.Page]`. -/
partial def fillRef (w : World) : TRef → TRef
  | .mk k as => .mk (fillType w k) (as.map (fillRef w))
  | .pair b c x y => .pair b c (fillRef w x) (fillRef w y)
  | .fn once m x y => .fn once m (fillRef w x) (fillRef w y)

/-- What the names of a part have become. The others stay as they are. -/
structure Renaming where
  fams : Std.HashMap String String := {}
  consts : Std.HashMap String String := {}

def Renaming.name (n : Renaming) (k : String) : String := (n.consts.get? k).getD (n.fams.getD k k)
def Renaming.map (n : Renaming) : UK3.SigMap := ⟨fun k => n.fams.getD k k,fun k => .global (n.consts.getD k k)⟩

/-- A part, with what its names became. -/
structure Placed where
  part : Part
  names : Renaming := {}

/-- Run a step of the translation in the linked world. A hole with type
parameters may be used at types that its own part never mentions, so what
fills it is made here. -/
def atUse (what : String) (w : World) (x : M α) : Err (α × World) :=
  match x.run w with
  | .ok r => return r
  | .error m => throw s!"what fills {what} does not work at these types: {m}"

/-- The linked program, with some declarations of a part in it. -/
structure Linking where
  out : World
  names : Renaming := {}
  /-- For each entry of the part, newest first, the name that fills it. -/
  fills : List (Option String) := []

/-- A term of the part as the linked program says it, with every body in its place. -/
def Linking.placed (l : Linking) (t : Expr) : Expr := l.out.env.kernel.view.act (l.names.map.act t)

def Linking.shape (l : Linking) (f : Family) : Family :=
  let at_ := fun (m : UK3.SigMap) (f : Family) => (⟨f.indices.map m.act,f.rows.map m.row⟩ : Family)
  at_ l.out.env.kernel.view (at_ l.names.map f)

/-- The next type of the part `w`. A type hole becomes the type that fills it. -/
def linkType (w : World) (l : Linking) (k : String) (share hole : Bool) (f : Family) : Err Linking := do
  let to := fun (l : Linking) name => {l with names := {l.names with fams := l.names.fams.insert k name}}
  let inst := w.insts.find? (·.family == k)
  if hole then
    let some i := inst | throw s!"nothing fills {k}"
    let ref := fillRef l.out i.ref
    if ref.key == i.ref.key then throw s!"nothing fills {i.ref.show true}"
    let (j,next) ← atUse (i.ref.show false) l.out (instance_ check synth ref)
    let l := {l with out := next}
    let l := to l j.family
    -- The hole is a name in the kernel, so the type that fills it gets one there.
    if next.env.kernel.level.contains k then return {l with fills := some k::l.fills}
    let ty := Kernel.typeOfHole (l.shape f)
    let some kernel := next.env.kernel.push (.const k ⟨if share then .copied else .index,ty⟩ (some (← j.whole next)))
      | throw s!"{j.ref.show true} does not have the indices or the usage of {i.ref.show true}"
    return {l with out := {next with env := {next.env with kernel}}, fills := some k::l.fills}
  let out := l.out
  let known := fun name => out.env.families.lookup name
  let same := fun name (shape : Family) => (known name).any fun (s,g) => (!share || s) &&
    (⟨g.indices.map out.env.kernel.view.act,g.rows.map out.env.kernel.view.row⟩ : Family) == shape
  -- A family names itself in its fields only through `child`.
  let shape := l.shape f
  -- What was an equation or a list at an unknown type is one at the type filling it.
  let twin := if isEq k then (out.env.families.find? fun (n,_) => isEq n && same n shape).map (·.1) else
    inst.bind fun i =>
      let ref := fillRef out i.ref
      if ref == i.ref then none else
      (out.insts.find? (·.ref == ref)).bind fun j => if same j.family shape then some j.family else none
  -- An equation is named after its type, so it is found again when a hole is
  -- filled at a type that only this part uses.
  let own := if isEq k then ((l.names.fams[(k.drop 1).toString]?).map ("=" ++ ·)).getD k else k
  let mut name := twin.getD own
  let mut found := twin.isSome
  -- Equations at closed types are numbered separately in each part.
  while !found && (known name).isSome do
    if same name shape then found := true
    else if isEq k then name := name ++ "'"
    else throw s!"{k} has two different meanings"
  let made : Made := .data name share false ⟨f.indices.map l.names.map.act,f.rows.map l.names.map.row⟩ none
  let out := if found then out else {out with env := out.env.know made}
  let l := to {l with out} name
  let kernel := l.out.env.kernel.learn w.env.kernel k name fun x => l.names.consts.getD x x
  let out := {out with env := {out.env with kernel}}
  let mut equalities := out.equalities
  if let some (a,_) := w.equalities.find? (·.2 == k) then
    let a ← compute (l.names.map.act a)
    if (equalities.lookup a).isNone then equalities := (a,name)::equalities
  -- A type that fills a later hole may be made of this one.
  let insts := (w.insts.filter (·.family == k)).filterMap fun i =>
    let ref := fillRef out i.ref
    if out.insts.any (·.ref == ref) then none else some {i with ref, family := name, sort := i.sort.map l.names.map.act}
  return {l with out := {out with equalities, insts := out.insts ++ insts}}

/-- The next function or law of the part `w`. What fills a hole is made at the
types of the hole, when nobody has used it there yet. -/
def linkTerm (w : World) (l : Linking) (k : String) (b : Binder) (body : Option Expr) : Err Linking := do
  let to := fun (l : Linking) name => {l with names := {l.names with consts := l.names.consts.insert k name}}
  let some body := body | do
    let some (used : FnEntry) := w.fns.lookup k | throw s!"nothing fills {k}"
    let base := if used.tps.isEmpty then k else (k.splitOn "[").head!
    unless l.out.fns.any (·.1 == base) do throw s!"nothing fills {k}"
    let (f,next) ← atUse (short k) l.out (demand used.decl.pos base (used.tps.map fun (_,t) => fillRef l.out t))
    let l := {l with out := next}
    let some g := next.env.globals.find? (·.name == f.key) | throw s!"nothing fills {k}"
    -- A law that only laws may use can be filled by any proof.
    unless b.mode == .index || g.binding.mode == b.mode do throw s!"{g.name} is used differently from {k}"
    return {to l f.key with fills := some f.key::l.fills}
  let l := {l with fills := none::l.fills}
  let out := l.out
  -- Two parts may contain the same declaration.
  if let some g := out.env.globals.find? (·.name == k) then
    let l' := to l k
    if (b.mode == .index || g.binding.mode == b.mode) && (out.env.kernel.bodies.get? k).any (fun t => t == l'.names.map.act body || out.env.kernel.view.act t == l'.placed body) then return l'
    throw s!"{k} has two different meanings"
  let act := l.names.map.act
  let env := out.env.know (.const k ⟨b.mode,act b.ty⟩ (some (act body)))
  let defs := if (w.defs.lookup k).isNone then out.defs else (k,expand out.defs (act body))::out.defs
  return to {l with out := {out with env, defs}} k

/-- Link the declarations of the part `w`, oldest first. -/
def linkAll (w out : World) : Err Linking := do
  let made := w.env.log.reverse.map (·.1)
  let some kernel := out.env.kernel.adopt ⟨_,w.env.kernel.log⟩ | throw "the parts do not have the same types"
  let out := {out with env := {out.env with kernel}}
  let l ← made.foldlM (init := {out}) fun l i => match i with
    | .data k share hole f _ => linkType w l k share hole f
    | .const k b body => linkTerm w l k b body
  let d := l.out.env.kernel
  if let some kernel := d.link w.env.kernel l.fills l.names.name l.names.map.act then
    return {l with out := {l.out with env := {l.out.env with kernel}}}
  -- Find the hole again, to name it.
  for i in made do
    if let .const k b none := i then
      let some g := l.out.env.globals.find? (·.name == l.names.name k) | continue
      unless (same (l.placed g.binding.ty) (l.placed b.ty)).isOk do throw s!"{g.name} does not have the type of {k}"
  throw "the parts do not fit together"

/-- Add one checked part. -/
def addPart (out : World) (p : Part) : Err (World × Placed) := do
  let w := p.world
  let out := {out with
    types := out.types ++ w.types.filter fun (k,_) => !out.types.any (·.1 == k)
    fillers := (out.fillers ++ w.fillers).eraseDups
    base := match out.base,w.base with
      | some a,some b => some {a with
          types := a.types ++ b.types.filter fun (k,_) => !a.types.any (·.1 == k)
          fns := a.fns ++ b.fns.filter fun (k,_) => !a.fns.any (·.1 == k)}
      | a,b => a.or b}
  let {out, names, ..} ← linkAll w out
  let go := fun t => expand out.defs (names.map.act t)
  let state := fun (e : FnEntry) => match e.state with
    | .done f => {e with
        state := .done {f with ty := go f.ty}
        tps := e.tps.map fun (x,t) => (x,fillRef out t)}
    | _ => e
  let shapes := w.shapes.map fun f => {f with body := go f.body, small := f.small.map (·.map go)}
  return ({out with
    fns := out.fns ++ (w.fns.filter fun (k,_) => !out.fns.any (·.1 == k) && names.consts.getD k k == k).map fun (k,e) => (k,state e)
    shapes := out.shapes ++ shapes.filter fun f => !out.shapes.any (·.key == f.key)},⟨p,names⟩)

/-- Put the checked parts together, fillers before their users. -/
def link (parts : List Part) : Err (World × List Placed) :=
  parts.foldlM (fun (out,done) p => do
    let (out,q) ← addPart out p
    return (out,done ++ [q])) (({} : World),[])

/-- What the authors of a part still have to give: the holes in its bodies,
and the holes of the Spec that it set out to fill. -/
def Part.owes (p : Part) : List Hole :=
  p.world.holes.filter fun h => match h.kind with
    | .assumed => p.spec.any fun s => h.key.startsWith (s ++ ".")
    | _ => true

/-- A checked program. `trials` still have to be read again with the source. -/
structure Built where
  world : World
  /-- The holes that the authors still have to fill. -/
  owed : List Hole := []
  trials : List (List Module × String × World) := []

/-- Check every module. When nothing fills a hole anywhere, the holes stay
unknown and nothing can be run. Nothing is linked while a part is unfinished. -/
def build (all : List Module) : Err Built := do
  let parts ← splitParts all
  let specs := parts.filterMap (·.spec)
  let holes := openHoles all
  let parts ← order specs (parts.length+1) parts []
  let trials := parts.flatMap fun p => p.trials.map fun t => (p.modules,t)
  if specs.isEmpty then
    let some p := parts.head? | throw "no modules"
    return ⟨p.world,p.owes,trials⟩
  let owed := parts.flatMap Part.owes
  if let some p := parts.head? then
    unless owed.isEmpty do return ⟨p.world,owed,trials⟩
  if let (p,x)::_ := holes then fail p s!"nothing fills {x}"
  let (w,_) ← link parts
  return ⟨{w with fillers := all.filterMap fun m => m.of.map (·,m.name)},[],trials⟩

/-! Running. The machine and the kernel compute the same call, and must agree. -/

/-- `Γ ⊢ ?m : A`, one variable of `Γ` on each line. -/
def Hole.show (h : Hole) : String :=
  let title := match h.kind with
    | .assumed => s!"{h.pos.show}: nothing fills {h.key}"
    | .wanted => s!"{h.pos.show}: {short h.key}"
    | .waiting _ => s!"{h.pos.show}: decided after the other holes"
  let budget := h.budget.filterMap fun (i,t) => match h.names[i]? with
    | some x => some s!"  {x}: {t}"
    | none => none
  let why := match h.kind with | .waiting t => [s!"  now {t}"] | _ => []
  "\n".intercalate ([title] ++ h.known.map ("    " ++ ·) ++ [s!"  ⊢ {h.asks}"] ++ budget ++ why)

def run (w : World) (key : String) (inputs : List String) : Err String := do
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
    let (x,w') ← (do full (← check {mods := e.scope} (← parseTerm src) a) : M Expr).run world
    world := w'
    call := .app call x
    ty := subst [x] t
  let env := world.env
  unless env.kernel.accepts call ty do throw (env.reason ty call)
  let value ← Machine.view env.kernel.families (← env.kernel.load call)
  let answer ← env.kernel.answer call
  unless value == (← UK25.payload env.kernel.families limit answer) do throw "the machine and the kernel disagree"
  -- What fills a type hole stays hidden in the output as well.
  return {world with readers := some e.scope, shapes := []}.print [] (← env.kernel.read answer)

end Surface
