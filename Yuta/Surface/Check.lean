import Yuta.Surface.Terms
import Yuta.Surface.Names

/-! Which names each module sees, and checking the modules seen together. -/
namespace Surface
open UK2 UK2.Expr
open YutaUsage (Mode)

/-- A name means what its own module declares, or else the only declaration in
sight. How a module is reached makes no difference. -/
def settled (all : List Module) (m : Module) (p : Pos) (who : String) (names : List String) : Err Unit := do
  let sight := visible all m
  for x in names.eraseDups do
    if let ks@(_::_::_) := Names.front (nameScopes all m sight x) then
      fail p s!"{who} uses {x}, which is declared in {" and in ".intercalate ks}; rename one, or declare {x} in {m.name}"

def load (all : List Module) (fillers : List (String × String)) (assume : Bool) : Err World := do
  let mut w : World := {fillers, assume}
  for m in all do
    if (all.filter (·.name == m.name)).length > 1 then fail m.pos s!"module {m.name} appears twice"
    for x in m.of.toList ++ m.via.toList ++ usesOf m do
      unless all.any (·.name == x) do fail m.pos s!"{m.name} refers to {x}, which was not given"
    let scope := visible all m
    let names := m.items.filterMap fun | .use .. => none | i => some i.name
    for i in m.items do
      unless (names.filter (· == i.name)).length < 2 do fail i.pos s!"{i.name} is declared twice in {m.name}"
      settled all m i.pos i.name i.refs
      let key := m.name ++ "." ++ i.name
      match i with
      | .use .. => pure ()
      | .data d =>
        if d.ctors.isNone && m.role != .spec then fail d.pos s!"only a Spec may leave {d.name} open"
        w := {w with types := w.types ++ [(key,d,scope)]}
      | .fn d =>
        if d.body.isNone && m.role != .spec then fail d.pos s!"only a Spec may leave {d.name} open"
        if d.law && m.role == .impl then fail d.pos s!"put the law {d.name} in a Proof or a Library"
        w := {w with fns := w.fns ++ [(key,{decl := d, scope})]}
  return {w with base := some {w with fillers := [], assume := true}}

/-- Check a function with type parameters at types nobody knows: what holds for
them holds for every type. A parameter is a resource, or information when the
function needs that. The world it was checked in is returned to be read again;
here only the holes are kept. -/
def generic (key : String) (d : FnDecl) : M (String × World) := do
  let start ← get
  let attempt := fun (info : Bool) => do
    let types := d.tparams.map fun t => (s!"{key}.{t}",({pos := d.pos, name := t, info, ctors := none} : DataDecl),([] : List String))
    let trial : M Unit := do
      modify fun w => {w with types := w.types ++ types}
      discard <| demand d.pos key (types.map fun (k,_) => .mk k [])
    return (trial.run start).map Prod.snd
  let found ← match ← attempt false,← attempt true with
    | .ok w,_ | _,.ok w => pure w
    | .error m,.error n => throw (if (n.splitOn "exactly once").length > 1 then m else n)
  modify fun w => {w with shorts := found.shorts.fold (·.insert) w.shorts, holes := w.holes ++ found.holes.filter fun h => !w.holes.any fun g => g.pos == h.pos}
  return (key,found)

/-- Elaborate every declaration that is wanted, then let the kernel rebuild all of them. -/
def checkAll (w : World) (wanted : String → Bool := fun _ => true) : Err (World × List (String × World)) := do
  let work : M (List (String × World)) := do
    for (key,d,_) in w.types.filter (wanted ·.1) do
      if d.tparams.isEmpty then
        let key := if d.ctors.isNone then fillType w key else key
        discard <| instance_ check synth (.mk key [])
    let fns := w.fns.filter (wanted ·.1)
    for (key,e) in fns do
      if e.decl.tparams.isEmpty then discard <| demand e.decl.pos key []
    (fns.filter fun (_,e) => !e.decl.tparams.isEmpty).mapM fun (key,e) => generic key e.decl
  let (trials,w) ← work.run w
  if !w.assume && w.holes.isEmpty then
    if let some e := w.env.globals.find? (·.source matches .external) then throw s!"nothing fills {e.name}"
  return (w,trials)

end Surface
