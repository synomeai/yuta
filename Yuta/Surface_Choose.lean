import Yuta.Surface_Approval

/-! Each named extension selects its own predecessor. Alternative paths
share a prefix, never declarations from a sibling. -/
namespace Surface.Choose

private def display : List String → String
  | [x] => x
  | xs => "(" ++ ", ".intercalate xs ++ ")"

private def chain (parts : List Spec) (externalName : Option String) :
    Nat → Spec → Err (List String)
  | 0,m => fail m.pos s!"cyclic extension at {m.name}"
  | n+1,m => do
    let some x := m.via | return [m.name]
    let some parent := parts.find? (·.name == x) | do
      if externalName == some x then return [x,m.name]
      fail m.pos s!"{m.name} needs {x} for {m.of.getD ""}"
    return (← chain parts externalName n parent) ++ [m.name]

private def validate (s : Spec) (parts : List Spec) (path : List String) : Err Unit := do
  let mut used := []
  for x in path do
    let some m := parts.find? (·.name == x) | continue
    for i in s.items.filter isHole do
      if let some d := itemOf m i.name then
        unless (match i,d with
          | .fn f,.fn g => f.law == g.law
          | .data _,.data _ => true
          | _,_ => false) do fail d.pos s!"wrong declaration for {s.name}.{i.name}"
        if used.contains i.name then fail d.pos s!"two fillings of {s.name}.{i.name}"
        used := i.name :: used

structure Choice where
  program : List Spec
  others : List (List Spec) := []
  unavailable : List (String × String) := []
  pending : Bool := false

/-- Include the selected parts of each imported Spec, recursively. This walk
only finds dependencies. It never groups parts into implementations. -/
def reach (ms : List Spec) (start : List String) : List String :=
  Names.walk (fun x => importsOf ms x ++ (ms.filter (·.of == some x)).map (·.name)) start (ms.map (·.name))

private def project (ms : List Spec) (keep : List String) : List Spec :=
  ms.filterMap fun m =>
    if m.of.isNone || keep.contains m.name then some {m with adoption := none} else none

/-- Only explicit imports and predecessors expose
concrete declarations. A reference to a Spec stops at its interface. -/
def scope (all : List Spec) (names : List String) : List Spec :=
  let seen := Names.walk (importsOf all) names (all.map (·.name))
  (all.filter fun m => seen.contains m.name).map fun m => {m with adoption := none}

/-- A missing implementation leaves its dependent proofs unread. -/
def deferred (all : List Spec) : List String := all.filterMap fun p => do
  let i ← p.via
  guard (!all.any (·.name == i) && all.any fun s =>
    p.of == some s.name && s.adoption.any (·.first == i))
  return s!"{p.pos.show}: {p.name} was not checked because {i} was not given"

/-- Report the whole inventory, even if a missing type prevents elaboration
of another part. Only used to explain a refusal. -/
private partial def sites : Syn → List (Pos × String)
  | .hole p x => [(p,x)]
  | .name _ _ xs => xs.flatMap sites
  | .call _ f xs => sites f ++ xs.flatMap sites
  | .bind _ _ _ ty x b => ty.toList.flatMap sites ++ sites x ++ sites b
  | .same _ x b | .rewrite _ _ x b => sites x ++ sites b
  | .cases _ x _ arms => sites x ++ arms.flatMap fun a => sites a.2
  | .tuple _ a b => a.ty.toList.flatMap sites ++ sites b
  | .arrow _ _ ps b | .lam _ ps b => ps.flatMap (fun a => a.ty.toList.flatMap sites) ++ sites b
  | .known _ => []

def inventory (all : List Spec) (missing : List String) (owed : List Hole := []) : List String := Id.run do
  let mut out := missing
  for s in all do
    if let some a := s.adoption then
      if let some p := a.rest.getLast?.filter (·.startsWith "?") then
        let prev := a.rest.dropLast.getLast?.getD a.first
        out := out ++ [s!"{p} : {s.name}({prev})"]
        let ms := scope all [s.name,prev]
        let goals := ((splitParts (oneName ms)).toOption.getD []).flatMap fun (_,_,w) => w.holes
        for i in residual ms s do
          let key := s.name ++ "." ++ i.name
          let goal := goals.find? (·.key == key)
          out := out ++ [(goal.map Hole.show).getD s!"{i.pos.show}: nothing fills {key}"]
    -- If incomplete declarations prevented elaboration, retain the source
    -- locations even when a type for the goal is not yet available.
    unless missing.isEmpty do
      for i in s.items do
        let .fn f := i | continue
        for (pos,x) in f.body.toList.flatMap sites do
          out := out ++ [s!"{pos.show}: {s.name}.{f.name}: ?{x}"]
  return (out ++ owed.map Hole.show).eraseDups

/-- A comparison sees the same input for every choice of the header term.
Where the files themselves give just one model it is still available. -/
def choose (all : List Spec) (comparing := false) : Err Choice := do
  for m in all do
    if (all.filter (·.name == m.name)).length > 1 then fail m.pos s!"module {m.name} appears twice"
    if let some s := m.of then
      let some spec := all.find? (·.name == s) | fail m.pos s!"{m.name} refers to {s}, which was not given"
      unless spec.of.isNone do fail m.pos s!"{m.name} fills {s}, which is not a Spec"
  let mut keep := []
  let mut rest := []
  let mut unavailable := []
  let mut pending := false
  for s in all.filter (·.of.isNone) do
    let parts := all.filter (·.of == some s.name)
    let externalName := (s.adoption.map (·.first)).filter fun x => !all.any (·.name == x)
    let mut cs := []
    for m in parts do
      let path ← chain parts externalName parts.length m
      validate s parts path
      if path.any (externalName == some ·) then continue
      -- A later body must never discharge an earlier conversion.
      if (scope all path).any (fun n => n.of == some s.name && !path.contains n.name) then
        fail m.pos s!"{m.name} imports an extension outside its path"
      if parts.any (·.via == some m.name) then
        rest := rest ++ [path]
      else cs := cs ++ [path]
    let mut chosen := match cs with | [c] => some c | _ => none
    if let some a := s.adoption then
      let names := a.first :: a.rest.filter (!·.startsWith "?")
      for (x,parent) in names.zip (none :: names.map some) do
        if let some m := all.find? (·.name == x) then
          unless m.of == some s.name do fail a.pos s!"{x} does not fill {s.name}"
          if let some prev := parent then
            if m.via != some prev then
              fail a.pos s!"type mismatch: {x} has type {s.name}({m.via.getD ""}), expected {s.name}({prev})"
      unless comparing do
        if a.rest.any (·.startsWith "?") then pending := true
        let absent := names.filter fun x => !parts.any (·.name == x)
        if absent.isEmpty then
          let some tip := parts.find? (·.name == names.getLast?.getD a.first) | fail a.pos "missing extension"
          chosen := some (← chain parts externalName parts.length tip)
        else
          unavailable := unavailable ++ [(s.name,s!"{s.name} needs {", ".intercalate absent}, which was not given")]
          chosen := none
    if chosen.isNone && cs.length > 1 && !unavailable.any (·.1 == s.name) then
      let names := (cs.map display).mergeSort (· ≤ ·)
      unavailable := unavailable ++ [(s.name,s!"{s.name} can be {" or ".intercalate names}; choose one in the Spec header")]
    keep := keep ++ chosen.toList.flatten
    for c in cs do
      if chosen != some c then
        rest := rest ++ [c]
  let program := project all keep
  let others := rest.map (scope all)
  return {program,others,unavailable,pending}

def Choice.blocked (c : Choice) (names : List String) : Option String :=
  let seen := reach c.program names
  (c.unavailable.find? (fun (s,_) => seen.contains s)).map Prod.snd

/-- An open interface can be checked on its own. Link only the modules that
do not depend on an unresolved choice. -/
def Choice.forCheck (c : Choice) : List Spec × List (List Spec) := Id.run do
  if c.unavailable.isEmpty || c.program.all (·.of.isNone) then return (c.program,c.others)
  let ready := c.program.filter fun m => (c.blocked [m.name]).isNone
  let open_ := c.program.filter (·.of.isNone)
  -- Check blocked fillers against open imports too, without trying to link.
  let jobs := if ready.any (·.of.isSome) then (ready,open_ :: c.others) else (open_,c.others)
  if c.program.any (fun m => m.of.isSome && !ready.any (·.name == m.name)) then
    return (jobs.1,c.program :: jobs.2)
  return jobs

/-- Why a declared function cannot run in the selected program. -/
def unready (all : List Spec) (c : Choice) (f : String) : Option String := do
  let home := if (f.splitOn ".").length > 1 then (f.splitOn ".").headD "" else ""
  let homes := fun (ms : List Spec) => ms.filter fun n =>
    (home == "" || home == n.name) && (itemOf n (lastName f)).any fun i => i matches .fn ..
  match homes c.program with
  | [] =>
    let n ← (homes all).head?
    let s ← n.of
    return (c.unavailable.lookup s).getD s!"{f} is in {n.name}, which was not adopted for {s}"
  | hs => c.blocked (hs.map (·.name))

/-- Inspect each candidate against its imports without asking for a link
order. Only the adopted program is linked, reread and used for execution.
Open declarations may remain assumptions. Body holes still count. -/
def inspect (ms : List Spec) : Err (List Hole) := do
  let parts ← splitParts (oneName ms)
  return (parts.flatMap fun (target,_,w) => owes target w).filter (!Requirements.delegated (fun _ => true) ·)

/-- Keep the first selection error, after checking the alternative paths. -/
def Choice.checkAvailable (c : Choice) : Err Unit := do
  if let (_,why)::_ := c.unavailable then throw why

def decided (all : List Spec) (comparing := false) : Err (List Spec) := do
  let c ← choose all comparing
  let (program,others) := c.forCheck
  let owed := (← others.mapM inspect).flatten
  unless owed.isEmpty do throw (unfinished (inventory all [] owed))
  unless comparing do c.checkAvailable
  return program
end Surface.Choose
