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
  go 16 [m.name] []
where
  go : Nat → List String → List String → List String
    | 0,_,seen | _,[],seen => seen.reverse
    | n+1,x::xs,seen =>
      if seen.contains x then go n xs seen else
      match all.find? (·.name == x) with
      | none => go n xs (x::seen)
      | some m => go n (xs ++ usesOf m ++ m.via.toList ++ m.of.toList) (x::seen)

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

/-- Elaborate every declaration, then let the kernel rebuild all of them. -/
def checkAll (w : World) : Err World := do
  let work : M Unit := do
    for (key,d,_) in w.types do
      if d.tparams.isEmpty then
        let key := if d.ctors.isNone then fillType w key else key
        discard <| instance_ check synth (.mk key [])
    for (key,e) in w.fns do
      if e.decl.tparams.isEmpty then discard <| demand e.decl.pos key []
    -- A function with type parameters is only read where it is used.
    for (key,e) in (← get).fns do
      let used := (← get).fns.any fun (k,_) => k.startsWith (key ++ "[")
      if !e.decl.tparams.isEmpty && (e.decl.body.any Syn.open_) && e.tps.isEmpty && !used then
        failAt e.decl.pos s!"{e.decl.name} has holes, but its type parameters are not known; use it once to see them"
  let (_,w) ← work.run w
  w.env.audit (!w.assume && w.holes.isEmpty)
  return w

end Surface
