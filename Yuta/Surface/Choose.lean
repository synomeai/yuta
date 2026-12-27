import Yuta.Surface.Approval

/-! Which implementation of a Spec a program has.

A Spec may have any number of implementations, and a program has one of them:
the one that `use Queue = Chain;` names. The others are left out, and what stays
is checked and linked like any program that never had them. So nothing here can
accept what `build` would refuse. Every implementation that is left out is
checked as well, in a program of its own.

A module that says `use Queue;` knows the Spec alone, whichever is chosen. A
module that says `use Chain;` names an implementation too. -/
namespace Surface
namespace Choose

/-- The implementations of the Spec `s`, each a list of modules. All that fills
the Spec is one, unless a hole is filled twice. Then `use` and `for` say what
belongs together. -/
def implementations (all : List Module) (s : String) : List (List String) := Id.run do
  let fill := all.filter (·.of == some s)
  if fill.isEmpty then return []
  let twice := (fill.flatMap fun m => m.items.filterMap fun | .use .. => none | i => some i.name)
    |>.any fun x => (all.find? (·.name == s)).any fun n => (itemOf n x).any isHole && (fillersOf all s x).length > 1
  if !twice then return [fill.map (·.name)]
  let to := fun (n : Module) => usesOf n ++ n.via.toList
  let near := fun x => fill.filterMap fun m =>
    if (to m).contains x || (fill.find? (·.name == x)).any fun n => (to n).contains m.name then some m.name else none
  let mut out : List (List String) := []
  for m in fill do
    unless out.any (·.contains m.name) do
      let mine := Names.walk near [m.name] (fill.map (·.name))
      out := out ++ [fill.filterMap fun n => if mine.contains n.name then some n.name else none]
  return out

/-- A Spec with more than one implementation. -/
structure Several where
  spec : String
  ways : List (List String)
  deriving Inhabited

/-- What an implementation is called: an Impl in it, if there is one. -/
def called (all : List Module) (way : List String) : String :=
  (way.find? fun x => all.any fun m => m.name == x && m.role == .impl).getD (way.headD "")

def sorted (xs : List String) : List String := xs.mergeSort (· ≤ ·)

/-- What is asked of the choice in the module `m`, with the place. -/
def wanted (ss : List Several) (m : Module) : List (Pos × Several × List String) :=
  ss.flatMap fun s => s.ways.flatMap fun way =>
    (m.picks.filterMap fun k => if k.spec == s.spec && way.contains k.impl then some (k.pos,s,way) else none) ++
    if m.of == some s.spec then [] else m.items.filterMap fun
      | .use p x => if way.contains x then some (p,s,way) else none
      | _ => none

/-- Follow imports and choices in the same walk. A choice can bring in
another module whose imports were not in the original program. A Spec with
only one implementation always brings all its parts along. -/
def closed (all : List Module) (ss : List Several) (start : List String) : List String :=
  let next := fun x =>
    let single := if ss.any (·.spec == x) then [] else
      (all.filter (·.of == some x)).map (·.name)
    let picks := (all.filter (·.name == x)).flatMap fun m => (wanted ss m).flatMap (·.2.2)
    importsOf all x ++ single ++ picks
  Names.walk next start (all.map (·.name))

/-- The program made of `start` and what it asks for. No Spec may have two. -/
def program (all : List Module) (ss : List Several) (start : List String) : Err (List Module) := do
  let names := closed all ss start
  let ms := all.filter fun m => names.contains m.name
  let asked := ms.flatMap (wanted ss)
  for s in ss do
    let here := s.ways.filter (·.any names.contains)
    if let a::b::_ := here then
      let why := fun way => ((asked.find? fun (_,t,w) => t.spec == s.spec && w == way).map fun (p,_) => s!" at {p.show}").getD ""
      let p := ((asked.filter fun (_,t,_) => t.spec == s.spec).getLast?.map Prod.fst).getD {}
      fail p s!"a program has one implementation of {s.spec}, but this one asks for {called all a}{why a} and for {called all b}{why b}"
  return ms.map fun m => {m with picks := []}

structure Choice where
  /-- What runs. No Spec has two implementations here. -/
  program : List Module
  /-- For every implementation that is left out, the program that it is checked in. -/
  others : List (List Module) := []
  /-- Specs with several implementations of which none was chosen. -/
  undecided : List Several := []

/-- What is wrong with the names, and with an implementation that is not whole. -/
private def sane (all : List Module) (ss : List Several) : Err Unit := do
  for m in all do
    for k in m.picks do
      for x in [k.spec,k.impl] do
        unless all.any (·.name == x) do fail k.pos s!"{m.name} refers to {x}, which was not given"
      unless all.any fun n => n.name == k.spec && n.role == .spec do fail k.pos s!"{k.spec} is not a Spec, so there is nothing to choose; write 'use {k.spec};'"
      unless all.any fun n => n.name == k.impl && n.of == some k.spec do fail k.pos s!"{k.impl} does not fill {k.spec}"
  for s in ss do
    let some spec := all.find? (·.name == s.spec) | continue
    let holes := spec.items.filter isHole
    let fill := fun (way : List String) (i : Item) => ((fillersOf all s.spec i.name).map (·.name)).filter way.contains
    let some bad := s.ways.find? fun way => holes.any fun i => (fill way i).length != 1 | continue
    let twiceIn := holes.findSome? fun i => do
      let n ← (fill bad i)[1]?
      return (← itemOf (← all.find? (·.name == n)) i.name).pos
    let at_ := twiceIn.getD (((all.find? fun m => bad.contains m.name).map (·.pos)).getD spec.pos)
    let listed := fun (is : List Item) => ", ".intercalate (is.map Item.name)
    let line := fun (way : List String) =>
      let open_ := holes.filter fun i => (fill way i).isEmpty
      let says := (if open_.isEmpty then [] else if open_.length == holes.length then ["fills nothing of it"] else [s!"leaves {listed open_} open"]) ++
        (holes.filter fun i => (fill way i).length > 1).map fun i => s!"fills {i.name} twice, in {" and in ".intercalate (fill way i)}"
      s!"\n  {", ".intercalate way}: {if says.isEmpty then "whole" else "; ".intercalate says}"
    for h in holes do
      if let a::b::_ := fillersOf all s.spec h.name then
        fail at_ (s!"{s.spec}.{h.name} is filled twice, by {a.name} and by {b.name}. Several implementations of {s.spec} have to be whole, each filling every hole once:" ++
          String.join (s.ways.map line) ++
          "\nWhat belongs to one implementation has to 'use' the rest of it, or be 'for' it")

def choose (all : List Module) : Err Choice := do
  let ss := all.filterMap fun m =>
    let ways := implementations all m.name
    if m.role == .spec && ways.length > 1 then some ⟨m.name,ways⟩ else none
  if ss.isEmpty && all.all (·.picks.isEmpty) then return {program := all}
  -- Said by `load`, before anything is chosen by a name.
  for m in all do
    if (all.filter (·.name == m.name)).length > 1 then fail m.pos s!"module {m.name} appears twice"
  sane all ss
  let optional := ss.flatMap fun s => s.ways.flatten
  let main ← program all ss ((all.map (·.name)).filter (!optional.contains ·))
  let has := fun (way : List String) => way.any fun x => main.any (·.name == x)
  let others ← ss.flatMap (·.ways) |>.filter (!has ·) |>.mapM (program all ss)
  return {program := main, others, undecided := ss.filter fun s => !s.ways.any has}

/-- The linker needs every hole filled as soon as there is a part to
link. Check the open interfaces and their clients together, and link the
independent modules on their own. Never omit a filler from both checks. -/
def Choice.forCheck (c : Choice) : List Module × List (List Module) := Id.run do
  if c.undecided.isEmpty || c.program.all (·.of.isNone) then return (c.program,c.others)
  let independent := c.program.filter fun m =>
    !(visible c.program m).any fun x => c.undecided.any (·.spec == x)
  if independent.any (·.of.isSome) && c.program.all (fun m => m.of.isNone || independent.any (·.name == m.name)) then
    return (independent,(c.program.filter (·.of.isNone)) :: c.others)
  return (c.program,c.others)

/-- How to say which one is meant. -/
def Several.show (all : List Module) (s : Several) : String :=
  let names := sorted (s.ways.map (called all))
  s!"{s.spec} can be {" or ".intercalate names}; say which in a Library, as in 'use {s.spec} = {names.headD ""};'"

/-- Why the function `f` or `Module.f` cannot be run in the program that was
chosen, though `all` declares it. -/
def unready (all : List Module) (c : Choice) (f : String) : Option String := do
  let m := if (f.splitOn ".").length > 1 then (f.splitOn ".").headD "" else ""
  let homes := fun (ms : List Module) => ms.filter fun n => (m == "" || m == n.name) && (itemOf n (lastName f)).any fun i => i matches .fn ..
  match homes c.program with
  | [] => do
    let n ← (homes all).head?
    let s ← n.of
    match c.undecided.find? (·.spec == s) with
    | some u => some (u.show all)
    | none => some s!"{f} is in {n.name}, but {s} is {((c.program.find? fun k => k.of == some s && k.role == .impl).map (·.name)).getD "another"} in this program"
  | hs => do
    let near := beside c.program hs
    let u ← c.undecided.find? fun u => near.any (·.name == u.spec)
    some (u.show all)

/-- The program for a command that needs one, after the others were checked. -/
def decided (all : List Module) : Err (List Module) := do
  let c ← choose all
  if let u::_ := c.undecided then throw (u.show all)
  for ms in c.others do discard <| certify build ms
  return c.program
end Choose
end Surface
