import Yuta.Surface.Check

namespace Surface.LoadIndex

private theorem present (ms : List Module) (x : String) :
    (!(ms.filter (·.name == x)).isEmpty) = ms.any (·.name == x) := by
  apply Bool.eq_iff_iff.mpr
  simp [List.filter_eq_nil_iff,List.any_eq_true]

private theorem spec (ms : List Module) (s : String) :
    ((ms.filter (·.name == s)).any fun n => n.role == .spec) =
    ms.any (fun n => n.name == s && n.role == .spec) := by
  simp

private theorem impl (ms : List Module) (i : String) (s : Option String) :
    ((ms.filter (·.name == i)).any fun n => n.role == .impl && n.of == s) =
    ms.any (fun n => n.name == i && n.role == .impl && n.of == s) := by
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true,and_assoc]

private def addType (w : World) (row : String × DataDecl × List String) :=
  {w with typeBy := ⟨_,rfl⟩, types := w.types ++ [row]}

private def addFn (w : World) (row : String × FnEntry) :=
  {w with fns := w.fns ++ [row], bySource := ⟨_,rfl⟩}

private def finish (w : World) :=
  {w with base := some {w with fillers := [], assume := true}}

def fast (all : List Module) (fillers : List (String × String)) (assume : Bool) (diagnose := false) : Err World := do
  let q := queries all
  let mut w : World := {fillers, assume, recovery := if diagnose then .go else .stop}
  for m in all do
    if (q.named m.name).length > 1 then fail m.pos s!"module {m.name} appears twice"
    for x in m.of.toList ++ m.via.toList ++ usesOf m do
      unless !(q.named x).isEmpty do fail m.pos s!"{m.name} refers to {x}, which was not given"
    if let some s := m.of then
      unless (q.named s).any fun n => n.role == .spec do fail m.pos s!"{m.name} fills {s}, which is not a Spec"
    if let some i := m.via then
      unless (q.named i).any fun n => n.role == .impl && n.of == m.of do
        fail m.pos s!"{m.name} is for {i}, which is not an Impl of {m.of.getD ""}"
    if let some a := m.adoption then fail a.pos "resolve the Spec selection before checking a part"
    let (scope,loop) := q.scope.get m
    if let some x := twice (usesOf m) then fail m.pos s!"{m.name} uses {x} twice"
    if let some x := loop then
      fail m.pos (if x == m.name then s!"{x} uses itself" else
        s!"{m.name} and {x} use each other, directly or through other modules")
    let names := m.items.filterMap fun | .use .. => none | i => some i.name
    let freq := frequency names
    let here := place all m scope
    for i in m.items do
      unless freq.get i.name < 2 do fail i.pos s!"{i.name} is declared twice in {m.name}"
      settled all m i.pos i.name (i.resolve here).item.names
      let key := m.name ++ "." ++ i.name
      match i with
      | .use .. => pure ()
      | .data d =>
        if d.ctors.isNone && m.role != .spec then fail d.pos s!"only a Spec may leave {d.name} open"
        w := addType w (key,d,scope)
      | .fn d =>
        if d.body.isNone && m.role != .spec then fail d.pos s!"only a Spec may leave {d.name} open"
        if d.law && (m.role == .impl || (m.role == .spec && d.body.isSome)) then
          fail d.pos s!"put the proof of {d.name} in a Proof"
        w := addFn w (key,{decl := d, scope})
  for m in all do
    for i in m.items do
      if i matches .use .. then continue
      if let a::b::_ := (if isHole i then [] else [m]) ++ q.fills m.name i.name then
        fail (((itemOf b i.name).map Item.pos).getD b.pos) s!"{m.name}.{i.name} is filled twice, by {a.name} and by {b.name}"
  return finish (functions (prepare w))

@[csimp] theorem load_eq : @load = @fast := by
  funext all fillers assume diagnose
  simp only [fast,functions_eq,prepare_eq,queries_eq,plain,ImportIndex.plain,frequency_eq,place_eq,present,spec,impl]
  rfl

end Surface.LoadIndex
