import Surface.Check
import Surface.Machine

/-! Filling holes. A module that uses a Spec is checked with that Spec's holes
unknown, so it cannot depend on what fills them. Linking then renames the holes
to what fills them. A declaration that was accepted is accepted under the new
names (`Param.Linked.data`, `Param.Linked.const`), so it is not checked again. -/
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

/-- A part, with what its names became. -/
structure Placed where
  part : Part
  names : Param.Names := {}

/-- Run a step of the translation in the linked world. A hole with type
parameters may be used at types that its own part never mentions, so what
fills it is made here. -/
def atUse (what : String) (w : World) (x : M α) : Err (α × World) :=
  match x.run w with
  | .ok r => return r
  | .error m => throw s!"what fills {what} does not work at these types: {m}"

/-- The linked program, with the declarations of a part as far as `d` in it. -/
structure Linking (hidden : String → Bool) (d : Param.Column) where
  out : World
  placing : Param.Placing hidden d out.env.column

section
variable {hidden : String → Bool} {d : Param.Column}

/-- The linked program has more declarations now. -/
def Linking.extend (l : Linking hidden d) (D : Param.Built d) (next : World) : Err (Linking hidden d) :=
  match l.placing.follow D next.env.log with
  | some p => return ⟨next,p⟩
  | none => throw "linking lost a declaration"

/-- Add a declaration that needs no check. -/
def Linking.add (out : World) (n : Param.Placing.Next hidden d out.env.column) : Linking hidden d :=
  ⟨{out with env := out.env.accept n.item n.ok},n.placing⟩

/-- The next type of the part `w`. A type hole becomes the type that fills it. -/
def linkType (w : World) (l : Linking hidden d) (D : Param.Built d) (f : Param.Decl) (ok : Param.FamilyOK d f) :
    Err (Linking hidden (d.push (.data f))) := do
  let k := f.name
  let θ := l.placing.names.map
  let inst := w.insts.find? (·.family == k)
  if let some i := inst.filter (·.opaque_) then
    let ref := fillRef l.out i.ref
    if ref.key == i.ref.key then throw s!"nothing fills {i.ref.show true}"
    let (j,next) ← atUse (i.ref.show false) l.out (instance_ check synth ref)
    let l ← l.extend D next
    let some p := l.placing.meetData D l.out.env.log.built f ok j.family |
      throw s!"{j.ref.show true} does not have the indices or the usage of {i.ref.show true}"
    return ⟨l.out,p⟩
  let out := l.out
  -- Compared with every body in place: a part that has a hole writes a name where
  -- another writes what fills it.
  let shape := (Param.SigMap.decl out.env.column.view (Param.dataOf θ f)).shape
  let fams := out.env.column.sig.fams
  -- What was an equation or a list at an unknown type is one at the type filling it.
  let twin := if isEq k then fams.find? fun g => isEq g.name && g.shape == shape else
    inst.bind fun i =>
      let ref := fillRef out i.ref
      if ref == i.ref then none else
      (out.insts.find? (·.ref == ref)).bind fun j =>
        fams.find? fun g => g.name == j.family && g.shape == shape
  -- An equation is named after its type, so it is found again when a hole is
  -- filled at a type that only this part uses.
  let own := if isEq k then ((l.placing.names.fams[(k.drop 1).toString]?).map ("=" ++ ·)).getD k else k
  let mut name := (twin.map (·.name)).getD own
  let mut known := twin.isSome
  -- Equations at closed types are numbered separately in each part.
  while !known && (fams.find name).isSome do
    if (fams.find name).any (·.shape == shape) then known := true
    else if isEq k then name := name ++ "'"
    else throw s!"{k} has two different meanings"
  let l ← if known then
      match l.placing.meetData D out.env.log.built f ok name with
      | some p => pure ⟨out,p⟩
      | none => throw s!"{k} has two different meanings"
    else match l.placing.addData D out.env.log.built f ok name with
      | some n => pure (Linking.add out n)
      | none => throw s!"{k} does not work with what fills its holes"
  let mut equalities := l.out.equalities
  if let some (a,_) := w.equalities.find? (·.2 == k) then
    let a ← compute (θ.act a)
    if (equalities.lookup a).isNone then equalities := (a,name)::equalities
  -- A type that fills a later hole may be made of this one.
  let insts := (w.insts.filter (·.family == k)).filterMap fun i =>
    let ref := fillRef l.out i.ref
    if l.out.insts.any (·.ref == ref) then none else some {i with ref, family := name, sort := i.sort.map θ.act}
  return ⟨{l.out with equalities, insts := l.out.insts ++ insts},l.placing⟩

/-- The next function or law of the part `w`. What fills a hole is made at the
types of the hole, when nobody has used it there yet. -/
def linkTerm (w : World) (l : Linking hidden d) (D : Param.Built d) (s : Param.Slot) (ok : Param.ConstOK d s) :
    Err (Linking hidden (d.push (.const s))) := do
  let k := s.name
  let some body := s.body | do
    let some (used : FnEntry) := w.fns.lookup k | throw s!"nothing fills {k}"
    let base := if used.tps.isEmpty then k else (k.splitOn "[").head!
    unless l.out.fns.any (·.1 == base) do throw s!"nothing fills {k}"
    let (f,next) ← atUse (short k) l.out (demand used.decl.pos base (used.tps.map fun (_,t) => fillRef l.out t))
    let l ← l.extend D next
    let some b := l.out.env.globals.find? (·.name == f.key) | throw s!"nothing fills {k}"
    -- A law that only laws may use can be filled by any proof.
    unless s.binding.mode == .index || b.binding.mode == s.binding.mode do throw s!"{b.name} is used differently from {k}"
    let some p := l.placing.meetConst D l.out.env.log.built s ok f.key | throw s!"{b.name} does not have the type of {k}"
    return ⟨l.out,p⟩
  let out := l.out
  let E := out.env.log.built
  -- Two parts may contain the same declaration.
  if let some p := l.placing.meetConst D E s ok k then return ⟨out,p⟩
  if (out.env.globals.find? (·.name == k)).isSome then throw s!"{k} has two different meanings"
  let some n := l.placing.addConst D E s ok k | throw s!"{short k} does not work with what fills its holes"
  let l := Linking.add out n
  let defs := if (w.defs.lookup k).isNone then out.defs else (k,expand out.defs (l.placing.names.map.act body))::out.defs
  return ⟨{l.out with defs},l.placing⟩
end

/-- Link the declarations of the part `w`, oldest first. -/
def linkAll (hidden : String → Bool) (w out : World) : {d : Param.Column} → Param.History d → Err (Linking hidden d)
  | _,.nil => return ⟨out,.start⟩
  | _,.push h (.data f) ok => do linkType w (← linkAll hidden w out h) h.built f ok
  | _,.push h (.const s) ok => do linkTerm w (← linkAll hidden w out h) h.built s ok

/-- Add one checked part. -/
def addPart (out : World) (p : Part) : Err (World × Placed) := do
  let w := p.world
  let out := {out with
    types := out.types ++ w.types.filter fun (k,_) => !out.types.any (·.1 == k)
    fillers := (out.fillers ++ w.fillers).eraseDups}
  let hidden := (w.insts.filter (·.opaque_)).map (·.family)
  let ⟨out,placing⟩ ← linkAll hidden.contains w out w.env.log
  let names := placing.names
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
  let some source := env.closed call ty | throw (env.reason ty call)
  let value ← Machine.view env (← Machine.load env source)
  let answer ← compute source
  unless value == (← UK25.payload env limit answer) do throw "the machine and the kernel disagree"
  -- What fills a type hole stays hidden in the output as well.
  return {world with readers := some e.scope, shapes := []}.print [] answer

end Surface
