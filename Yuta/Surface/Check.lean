import Yuta.Surface.Terms
import Yuta.Surface.Resolve
import Yuta.Surface.LoadIndex

/-! Which names each module sees, and checking the modules seen together. -/
namespace Surface
open UK2 UK2.Expr
open YutaUsage (Mode)

/-- A name means what its own module declares, or else the only declaration in
sight. How a module is reached makes no difference. -/
def settled (all : List Module) (m : Module) (p : Pos) (who : String) (names : List Name) : Err Unit := do
  for x in names.eraseDups do
    match x with
    | .decl [] x | .ctor [] x =>
      let [k,y] := x.splitOn "." | continue
      unless all.any (·.name == k) do fail p s!"{who} uses {x}, but there is no {k}"
      unless (visible all m).contains k do fail p s!"{who} uses {x}, but {m.name} does not use {k}"
      fail p s!"{who} uses {x}, but {k} does not declare {y}"
    | .decl ks@(_::_::_) x =>
      let ks := ks.map fun k => (k.splitOn ".").headD ""
      fail p s!"{who} uses {x}, which is declared in {" and in ".intercalate ks}; write {" or ".intercalate (ks.map (· ++ "." ++ x))}"
    | _ => pure ()

def load (all : List Module) (fillers : List (String × String)) (assume : Bool) (diagnose := false) : Err World := do
  let mut w : World := {fillers, assume, recovery := if diagnose then .go else .stop}
  for m in all do
    if (all.filter (·.name == m.name)).length > 1 then fail m.pos s!"module {m.name} appears twice"
    for x in m.of.toList ++ m.via.toList ++ usesOf m do
      unless all.any (·.name == x) do fail m.pos s!"{m.name} refers to {x}, which was not given"
    if let some s := m.of then
      unless all.any fun n => n.name == s && n.role == .spec do fail m.pos s!"{m.name} fills {s}, which is not a Spec"
    if let some i := m.via then
      unless all.any fun n => n.name == i && n.role == .impl && n.of == m.of do
        fail m.pos s!"{m.name} is for {i}, which is not an Impl of {m.of.getD ""}"
    if let some a := m.adoption then fail a.pos "resolve the Spec selection before checking a part"
    let scope := visible all m
    if let some x := twice (usesOf m) then fail m.pos s!"{m.name} uses {x} twice"
    if let some x := circle all m scope then
      fail m.pos (if x == m.name then s!"{x} uses itself" else
        s!"{m.name} and {x} use each other, directly or through other modules")
    let names := m.items.filterMap fun | .use .. => none | i => some i.name
    for i in m.items do
      unless (names.filter (· == i.name)).length < 2 do fail i.pos s!"{i.name} is declared twice in {m.name}"
      settled all m i.pos i.name (i.resolve (.at all m)).item.names
      let key := m.name ++ "." ++ i.name
      match i with
      | .use .. => pure ()
      | .data d =>
        if d.ctors.isNone && m.role != .spec then fail d.pos s!"only a Spec may leave {d.name} open"
        w := {w with typeBy := ⟨_,rfl⟩, types := w.types ++ [(key,d,scope)]}
      | .fn d =>
        if d.body.isNone && m.role != .spec then fail d.pos s!"only a Spec may leave {d.name} open"
        if d.law && m.role == .impl then fail d.pos s!"put the law {d.name} in a Proof or a Library"
        w := {w with bySource := ⟨_,rfl⟩, fns := w.fns ++ [(key,{decl := d, scope})]}
  for m in all do
    for i in m.items do
      if i matches .use .. then continue
      if let a::b::_ := (if isHole i then [] else [m]) ++ fillersOf all m.name i.name then
        fail (((itemOf b i.name).map Item.pos).getD b.pos) s!"{m.name}.{i.name} is filled twice, by {a.name} and by {b.name}"
  return {w with base := some {w with fillers := [], assume := true}}

/-- Check a function with type parameters at types nobody knows: what holds for
them holds for every type. A parameter is a resource, or information when the
function needs that. The world it was checked in is returned to be read again;
here only the holes are kept. -/
def generic (key : String) (d : FnDecl) : M (String × World) := do
  let start ← get
  let attempt := fun (recovery : Recovery) (info : Bool) => do
    let types := d.tparams.map fun t => (s!"{key}.{t}",({pos := d.pos, name := t, info, ctors := none} : DataDecl),([] : List String))
    let trial : M Unit := do
      modify fun w => {w with typeBy := ⟨_,rfl⟩, types := w.types ++ types}
      discard <| demand d.pos key (types.map fun (k,_) => .mk k [])
    return (trial.run {start with recovery}).map Prod.snd
  let found ← match ← attempt .stop false,← attempt .stop true with
    | .ok w,_ | _,.ok w => pure w
    | .error m,.error n =>
      -- As information it was used twice or not at all, so it is a resource.
      let resource := n.usage
      let refused := if resource then m else n
      if start.recovery matches .stop then throw refused
      match ← attempt start.recovery (!resource) with
      | .ok w => pure w
      | .error _ => throw refused
  modify fun w => {w.learn found with holes := w.holes ++ found.holes.filter fun h => !w.holes.any fun g => g.pos == h.pos}
  return (key,found)

/-- Check a data type with type parameters at information nobody knows, whether
or not something uses it. A resource in its place can only be refused for what
it is, which is asked where the type is used. -/
def genericData (key : String) (d : DataDecl) : M (String × World) := do
  let types := d.tparams.map fun t => (s!"{key}.{t}",({pos := d.pos, name := t, info := true, ctors := none} : DataDecl),([] : List String))
  let trial : M Unit := do
    modify fun w => {w with typeBy := ⟨_,rfl⟩, types := w.types ++ types}
    discard <| instance_ check synth (.mk key (types.map fun (k,_) => .mk k []))
  let (_,found) ← (trial.run (← get) : Except Refusal (Unit × World))
  return (key,found)

/-- A check that shows the world after each step on the way. What it gives does
not depend on who looks. -/
inductive Steps (α : Type) where
  | done (r : Err α)
  | seen (w : World) (rest : Unit → Steps α)

namespace Steps

def bind : Steps α → (α → Steps β) → Steps β
  | .done (.ok a),f => f a
  | .done (.error m),_ => .done (.error m)
  | .seen w rest,f => .seen w fun u => (rest u).bind f

instance : Monad Steps where
  pure a := .done (.ok a)
  bind := bind

instance : MonadLift Err Steps := ⟨.done⟩
instance : MonadLift M (StateT World Steps) := ⟨fun x w => .done ((x w).mapError Refusal.show)⟩

def last : Steps α → Err α
  | .done r => r
  | .seen _ rest => (rest ()).last

/-- Look at each world as soon as it is there. -/
def follow (look : World → IO Unit) : Steps α → IO (Err α)
  | .done r => return r
  | .seen w rest => do
    look w
    follow look (rest ())

end Steps

/-- The declarations, each after those that it uses and that do not
use it. When one is refused, what it uses need not be read again. -/
def inOrder (fillers : List (String × String)) (fns : List (String × FnEntry)) : List (String × FnEntry) :=
  let known := fns.foldl (fun m (k,_) => m.insert k) ({} : Std.HashSet String)
  let uses : Std.HashMap String (List String) := fns.foldl (fun m ((k,e) : String × FnEntry) =>
    let near := match e.decl.body with
      | some _ => (Item.fn e.decl).refs.eraseDups.flatMap fun x => e.scope.map (· ++ "." ++ x)
      | none => fillers.filterMap fun (p : String × String) =>
        if k == p.1 ++ "." ++ e.decl.name then some (p.2 ++ "." ++ e.decl.name) else none
    m.insert k (near.filter known.contains)) {}
  let users := uses.fold (fun m k ks => ks.foldl (fun m u => m.insert u (k :: m.getD u [])) m) ({} : Std.HashMap String (List String))
  let start : Std.HashSet String × List String := ({},[])
  -- Those that use each other are together: each is reached from the other, both ways round.
  let fuel := fns.length
  let (_,late) := fns.foldl (fun st (k,_) => visit uses fuel k st) start
  let (_,mates) := late.foldl (fun (seen,mates) k =>
    let (seen,group) := visit users fuel k (seen,[])
    (seen,group.foldl (fun m x => m.insert x group) mates)) (start.1,({} : Std.HashMap String (List String)))
  let next := uses.map fun k _ => ((mates.getD k []).flatMap fun x => uses.getD x []).filter fun x => !(mates.getD k []).contains x
  let (_,order) := fns.foldl (fun st (k,_) => visit next fuel k st) start
  LoadIndex.entries fns order.reverse
where
  visit (next : Std.HashMap String (List String)) : Nat → String → Std.HashSet String × List String → Std.HashSet String × List String
    | 0,_,st => st
    | n+1,k,(seen,out) =>
      if seen.contains k then (seen,out) else
      let (seen,out) := (next.getD k []).foldl (fun st u => visit next n u st) (seen.insert k,out)
      (seen,k :: out)

/-- Elaborate every declaration that is wanted, then let the kernel rebuild all of them. -/
def checkUsing (w : World) (wanted : String → Bool) (visit : String → FnEntry → M Bool) :
    Steps (World × List (String × World) × Nat) := do
  let retry : {α : Type} → M α → M (Option α) := fun x => do
    let before ← get
    try some <$> x catch m => do
      if w.recovery matches .stop then throw m
      set {before with failed := before.failed ++ [m.show]}
      return none
  let step : {α : Type} → M α → StateT World Steps (Option α) := fun x => do
    let a ← (retry x : M _)
    unless w.recovery matches .stop do fun w => .seen w fun _ => pure ((),w)
    return a
  let work : StateT World Steps (List (String × World) × Nat) := do
    let mut used := 0
    for (key,d,_) in w.types.filter (wanted ·.1) do
      if d.tparams.isEmpty then
        let key := if d.ctors.isNone then fillType w key else key
        discard <| (instance_ check synth (.mk key []) : M _)
    let fns := w.fns.filter (wanted ·.1)
    for (key,e) in inOrder w.fillers fns do
      if e.decl.tparams.isEmpty then
        if (← step (visit key e)).getD false then used := used + 1
    let datas ← (w.types.filter fun (k,d,_) => wanted k && !d.tparams.isEmpty && d.ctors.isSome).filterMapM fun (key,d,_) => step (genericData key d)
    let fns ← (fns.filter fun (_,e) => !e.decl.tparams.isEmpty).filterMapM fun (key,e) => step (generic key e.decl)
    return (datas ++ fns,used)
  let (trials,w) ← work.run w
  if !w.assume && w.holes.isEmpty then
    if let some e := w.env.globals.find? (·.source matches .external) then (throw s!"nothing fills {e.name}" : Err Unit)
  return ({w with recovery := .stop},trials)

def checkAll (w : World) (wanted : String → Bool := fun _ => true) : Steps (World × List (String × World)) := do
  let (w,trials,_) ← checkUsing w wanted fun key e => do
    discard <| demand e.decl.pos key []
    return false
  return (w,trials)

end Surface
