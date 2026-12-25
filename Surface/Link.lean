import Surface.Check
import Surface.Machine
import research.UK3.Closed

/-! Filling holes. A module that uses a Spec is checked with that Spec's holes
unknown, so it cannot depend on what fills them. Linking then puts the fillers
in place of the unknowns, and the kernel checks the closed result. -/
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

def rename (fams : List (String × String)) (globals : List (String × Expr)) : Expr → Expr
  | .global k => (globals.lookup k).getD (.global k)
  | .pi k b a t => .pi k b (rename fams globals a) (rename fams globals t)
  | .lam k b a t => .lam k b (rename fams globals a) (rename fams globals t)
  | .app f x => .app (rename fams globals f) (rename fams globals x)
  | .sigma b c a t => .sigma b c (rename fams globals a) (rename fams globals t)
  | .pack s x y => .pack (rename fams globals s) (rename fams globals x) (rename fams globals y)
  | .split x m t => .split (rename fams globals x) (rename fams globals m) (rename fams globals t)
  | .fam k xs => .fam ((fams.lookup k).getD k) (xs.map (rename fams globals))
  | .intro k j xs => .intro ((fams.lookup k).getD k) j (xs.map (rename fams globals))
  | .elim k r m bs x => .elim ((fams.lookup k).getD k) r (rename fams globals m) (bs.map (rename fams globals)) (rename fams globals x)
  | .var i => .var i
  | .univ l => .univ l

def renameFamily (go : Expr → Expr) (f : Family) : Family :=
  let binder := fun b : Binder => {b with ty := go b.ty}
  ⟨f.indices.map go,f.rows.map fun r => ⟨r.fields.map (fun
    | .stored b => .stored (binder b)
    | .child m ix => .child m (ix.map go)),r.result.map go⟩⟩

/-- Follow every hole in a type, `List[Queue.Page]` to `List[Chain.Page]`. -/
partial def fillRef (w : World) : TRef → TRef
  | .mk k as => .mk (fillType w k) (as.map (fillRef w))

structure Linked where
  world : World := {}
  fams : List (String × String) := []
  globals : List (String × Expr) := []

/-- Add one checked part. Unknowns become the terms that were linked before. -/
def Linked.add (l : Linked) (p : Part) : Err Linked := do
  let w := p.world
  let mut out := l.world
  let mut fams := l.fams
  let mut globals := l.globals
  for (k,info,f) in w.env.families.reverse do
    if (fams.lookup k).isSome then continue
    if let some i := w.insts.find? fun i => i.family == k && i.opaque_ then
      let hole := i.ref.key
      let some j := out.insts.find? fun j => j.ref.args == i.ref.args &&
          j.ref.key == fillType out hole && j.ref.key != hole
        | throw s!"nothing fills {i.ref.show true}"
      let some (_,given,g) := out.env.families.find? (·.1 == j.family) | throw s!"nothing fills {i.ref.show true}"
      unless f.indices.map (rename fams globals) == g.indices && (given || !info) do
        throw s!"{j.ref.show true} does not have the indices or the usage of {i.ref.show true}"
      fams := (k,j.family)::fams
      continue
    let shape := renameFamily (rename fams globals) f
    -- What was an equation or a list at an unknown type is one at the type filling it.
    let twin := if isEq k then out.env.families.find? fun (n,_,g) => isEq n && g == shape else
      match w.insts.find? (·.family == k) with
      | none => none
      | some i =>
        let ref := fillRef out i.ref
        if ref == i.ref then none else
        (out.insts.find? (·.ref == ref)).bind fun j =>
          out.env.families.find? fun (n,_,g) => n == j.family && g == shape
    let mut name := (twin.map Prod.fst).getD k
    let mut known := twin.isSome
    -- Equations at closed types are numbered separately in each part.
    while !known && (out.env.families.lookup name).isSome do
      if (out.env.families.lookup name).any (·.2 == shape) then known := true
      else if isEq k then name := name ++ "'"
      else throw s!"{k} has two different meanings"
    fams := (k,name)::fams
    unless known do
      out := {out with env := ← if info then declareData out.env name shape else declare out.env name shape}
  out := {out with
    insts := out.insts ++ w.insts.filterMap (fun i =>
      let ref := fillRef out i.ref
      if i.opaque_ || out.insts.any (·.ref == ref) then none else some {i with ref, family := (fams.lookup i.family).getD i.family, sort := i.sort.map (rename fams globals)})
    types := out.types ++ w.types.filter fun (k,_) => !out.types.any (·.1 == k)
    fillers := (out.fillers ++ w.fillers).eraseDups}
  for e in w.env.globals.reverse do
    if (globals.lookup e.name).isSome || out.env.globals.any (·.name == e.name) then continue
    let go := rename fams globals
    match e.source with
    | .definition body =>
      let ty := go e.binding.ty
      let add := fun t => out.env.extend ⟨e.name,{e.binding with ty},.definition t⟩
      let whole := (w.defs.lookup e.name).map go
      let env ← match add (go body),whole with
        | .ok env,_ => pure env
        | .error _,some t => add t
        | .error m,none => throw s!"{short e.name}: {m}"
      out := {out with env, defs := match whole with | some t => (e.name,t)::out.defs | none => out.defs}
    | _ =>
      if let some (_,ty,t) := w.unspent.find? (·.1 == e.name) then
        let (ty,t) := (go ty,go t)
        UK2.same (← infer out.env 512 false [] t).ty ty
        out := {out with
          env := ← out.env.extend ⟨e.name,⟨reuse,ty⟩,.external⟩
          unspent := (e.name,ty,t)::out.unspent}
        continue
      let some (f : FnEntry) := out.fns.lookup e.name | throw s!"nothing fills {e.name}"
      let .done f := f.state | throw s!"nothing fills {e.name}"
      UK2.same f.ty (go e.binding.ty)
      globals := (e.name,(out.defs.lookup f.key).getD (.global f.key))::globals
  let state := fun (e : FnEntry) => match e.state with
    | .done f => {e with state := .done {f with ty := rename fams globals f.ty}}
    | _ => e
  let shapes := w.shapes.map fun f => {f with body := rename fams globals f.body, small := f.small.map (·.map (rename fams globals))}
  return ⟨{out with
    fns := out.fns ++ (w.fns.filter fun (k,_) => !out.fns.any (·.1 == k)).map fun (k,e) => (k,state e)
    shapes := out.shapes ++ shapes.filter fun f => !out.shapes.any (·.key == f.key)},fams,globals⟩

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
  let mut l : Linked := {}
  for p in parts do l ← l.add p
  l.world.audit
  return ⟨{l.world with fillers := all.filterMap fun m => m.of.map (·,m.name)},[],trials⟩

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
  let some whole := w.defs.lookup f.key | throw s!"nothing fills {short key}"
  let mut world := w
  let mut ty := f.ty
  let mut source := whole
  if f.thunk then
    let .pi _ _ _ t := ty | throw "arity"
    ty := t
    source := .app source nothing
  for src in inputs do
    let .pi _ _ a t ← norm 512 ty | throw "arity"
    let (x,w') ← (do full (← check {mods := e.scope} (← parseTerm src) a) : M Expr).run world
    world := w'
    source := .app source x
    ty := subst [x] t
  let env := world.env
  -- `build` has audited the declarations. Reading an input may add types.
  if env.families.length != w.env.families.length || env.globals.length != w.env.globals.length then world.audit
  -- An input may be any size. `infer` descends the term, which is finite, and
  -- `Closed.normalize` gives the kernel's normal form (`UK3.Closed.agrees`).
  let p ← infer env UK3.Closed.enough true [] source
  UK2.same p.ty ty
  let value ← Machine.view env (← Machine.load env source)
  let answer ← UK3.Closed.normalize env source
  unless value == (← UK25.payload env UK3.Closed.enough answer) do throw "the machine and the kernel disagree"
  -- What fills a type hole stays hidden in the output as well.
  return {world with readers := some e.scope, shapes := []}.print [] answer

end Surface
