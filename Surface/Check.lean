import Surface.Terms

/-! Which names each module sees, and checking the modules seen together. -/
namespace Surface
open UK2 UK2.Expr
open YutaUsage (Mode)

private def usesOf (m : Module) : List String := m.items.filterMap fun
  | .use _ x => some x
  | _ => none

/-- The modules whose names a module may write, nearest first. -/
def visible (all : List Module) (m : Module) : List String :=
  -- Each module is opened once, so the names it adds bound the work.
  go (all.foldl (fun n m => n + (usesOf m).length + 2) 1) [m.name] []
where
  go : Nat → List String → List String → List String
    | 0,_,seen | _,[],seen => seen.reverse
    | n+1,x::xs,seen =>
      if seen.contains x then go n xs seen else
      match all.find? (·.name == x) with
      | none => go n xs (x::seen)
      | some m => go n (xs ++ usesOf m ++ m.via.toList ++ m.of.toList) (x::seen)

/-- What a module opens itself. -/
private def opens (m : Module) : List String := usesOf m ++ m.via.toList ++ m.of.toList

/-- The modules that a name may come from: its own, or else all that declare it
in the fewest steps from here. A hole and what fills it are one name. -/
def origins (all : List Module) (m : Module) (x : String) : List String :=
  go all.length [m.name] [m.name]
where
  item (n : String) : Option Item := (all.find? (·.name == n)).bind fun m =>
    m.items.find? fun i => !(i matches .use ..) && i.name == x
  hole (n : String) : Bool := match item n with
    | some (.data d) => d.ctors.isNone
    | some (.fn d) => d.body.isNone
    | _ => false
  go : Nat → List String → List String → List String
    | 0,_,_ => []
    | n+1,level,seen =>
      let found := level.filter fun k => (item k).isSome
      let filled := (all.filter (found.contains ·.name)).filterMap (·.of)
      let found := found.filter fun k => !(hole k && filled.contains k)
      if !found.isEmpty then found else
      let next := (level.flatMap fun k => ((all.find? (·.name == k)).map opens).getD []).eraseDups.filter (!seen.contains ·)
      go n next (seen ++ next)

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
      for x in i.refs.eraseDups do
        if let ks@(_::_::_) := origins all m x then
          fail i.pos s!"{i.name} uses {x}, which is declared in {" and in ".intercalate ks}; rename one, or declare {x} in {m.name}"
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
  return w

/-- An unknown type is declared as a type without constructors. The kernel
would let anything follow from a value of it, but its filler may have values.
So no accepted term may take one apart, however the term was made. -/
def World.keepsHidden (w : World) : Err Unit := do
  let hidden := (w.insts.filter (·.opaque_)).map (·.family)
  let opens := fun t => !UK3.avoids (hidden.contains ·) t
  for e in w.env.globals do
    let body := match e.source with | .definition t => [t] | _ => []
    if (e.binding.ty :: body).any opens then throw s!"{short e.name} depends on what fills a hidden type"
  for (k,ty,t) in w.unspent do
    if [ty,t].any opens then throw s!"{short k} depends on what fills a hidden type"
  for (k,_,f) in w.env.families do
    if (f.indices ++ f.rows.flatMap fun r => r.result ++ r.fields.map fun
        | .stored b => b.ty
        | .child _ ix => .fam k ix).any opens then
      throw s!"{k} depends on what fills a hidden type"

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
      let w ← get
      w.audit false
      w.keepsHidden
    return (trial.run start).map Prod.snd
  let found ← match ← attempt false,← attempt true with
    | .ok w,_ | _,.ok w => pure w
    | .error m,.error n => throw (if (n.splitOn "exactly once").length > 1 then m else n)
  modify fun w => {w with holes := w.holes ++ found.holes.filter fun h => !w.holes.any fun g => g.pos == h.pos}
  return (key,found)

/-- Elaborate every declaration, then let the kernel rebuild all of them. -/
def checkAll (w : World) : Err (World × List (String × World)) := do
  let work : M (List (String × World)) := do
    for (key,d,_) in w.types do
      if d.tparams.isEmpty then
        let key := if d.ctors.isNone then fillType w key else key
        discard <| instance_ check synth (.mk key [])
    for (key,e) in w.fns do
      if e.decl.tparams.isEmpty then discard <| demand e.decl.pos key []
    (w.fns.filter fun (_,e) => !e.decl.tparams.isEmpty).mapM fun (key,e) => generic key e.decl
  let (trials,w) ← work.run w
  w.audit (!w.assume && w.holes.isEmpty)
  w.keepsHidden
  return (w,trials)

end Surface
