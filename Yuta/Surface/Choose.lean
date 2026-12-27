import Yuta.Surface.Approval

/-! A candidate is an implementation and a proof indexed by that implementation.
The term in a Spec header selects one candidate. It is neither an import nor
part of the interface checked by the builder. -/
namespace Surface.Choose

def lawHole : Item → Bool
  | .fn f => f.law && f.body.isNone
  | _ => false

private def operations (s : Module) := s.items.any fun i => isHole i && !lawHole i

structure Candidate where
  impl : Option String
  proof : Option String
  deriving BEq, Inhabited

def Candidate.names (c : Candidate) := c.impl.toList ++ c.proof.toList

def Candidate.show (c : Candidate) : String :=
  match c.names with
  | [x] => x
  | xs => "(" ++ ", ".intercalate xs ++ ")"

private def proofType (s : String) (impl : Option String) :=
  s ++ (impl.map (fun i => "(" ++ i ++ ")")).getD ""

/-- Each proof determines the first projection of its pair. An implementation
with no proof still has to be checked. -/
private def candidates (parts : List Module) : List Candidate :=
  let proofs := parts.filter (·.role == .proof)
  let alone := parts.filter fun m => m.role == .impl && !proofs.any (·.via == some m.name)
  proofs.map (fun p => ⟨p.via,some p.name⟩) ++ alone.map (fun i => ⟨some i.name,none⟩)

/-- A pair degenerates to a single term when there is just one obligation. -/
private def term (s : Module) (a : Adoption) : Err Candidate := do
  let ops := operations s
  let laws := s.items.any lawHole
  if ops && laws then
    unless a.evidence.isSome do fail a.pos s!"{s.name} needs an implementation and its proof"
    return ⟨some a.first,a.evidence⟩
  if a.evidence.isSome then fail a.pos s!"{s.name} needs only one name"
  if ops then return ⟨some a.first,none⟩
  if laws then return ⟨none,some a.first⟩
  fail a.pos s!"{s.name} has no holes to fill"

/-- Check the names even for candidates that will be left out. An absent
component of the selected pair is an external reference, not another choice. -/
private def validate (all : List Module) (s : Module) (parts : List Module)
    (want : Option Candidate) : Err Unit := do
  let lookup := fun x => all.find? (·.name == x)
  if let some c := want then
    let pos := (s.adoption.map (·.pos)).getD s.pos
    if let some i := c.impl.bind lookup then
      unless i.role == .impl && i.of == some s.name do fail pos s!"type mismatch: {i.name} is not an Impl of {s.name}"
    if let some p := c.proof.bind lookup then
      let need := proofType s.name c.impl
      unless p.role == .proof && p.of == some s.name && p.via == c.impl do
        let found := if p.role == .proof then proofType (p.of.getD "") p.via else "not a proof"
        fail pos s!"type mismatch: {p.name} has type {found}, expected {need}"
  for m in parts do
    if m.role == .proof then
      if let some x := m.via then
        match lookup x with
        | some i => unless i.role == .impl && i.of == some s.name do
            fail m.pos s!"{m.name} is for {x}, which is not an Impl of {s.name}"
        | none => unless want.any (·.impl == some x) do
            fail m.pos s!"{m.name} refers to {x}, which was not given"
      else if operations s then
        fail m.pos s!"{m.name} needs an implementation; write 'Proof {m.name} : {s.name}(ImplName)'"
    for i in s.items.filter isHole do
      if let some d := itemOf m i.name then
        if lawHole i != (m.role == .proof) then
          fail d.pos s!"only {if lawHole i then "a Proof" else "an Impl"} may fill {s.name}.{i.name}"

/-- Missing declarations belong to the individual part, even when another
part supplies a declaration of the same name. -/
private def missing (s : Module) (m : Module) : List String :=
  s.items.filterMap fun i => do
    guard (isHole i && lawHole i == (m.role == .proof) && (itemOf m i.name).isNone)
    return s!"{m.pos.show}: {m.name}: nothing fills {s.name}.{i.name} (declared at {i.pos.show})"

structure Choice where
  program : List Module
  others : List (List Module) := []
  unavailable : List (String × String) := []
  pending : List (String × String) := []

/-- Include the selected parts of each imported Spec, recursively. This walk
only finds dependencies. It never groups parts into implementations. -/
private def reach (ms : List Module) (start : List String) : List String :=
  Names.walk (fun x => importsOf ms x ++ (ms.filter (·.of == some x)).map (·.name)) start (ms.map (·.name))

private def project (ms : List Module) (keep : List String) : List Module :=
  ms.filterMap fun m =>
    if m.of.isNone || keep.contains m.name then some {m with adoption := none} else none

/-- A comparison sees the same input for every choice of the header term.
Where the files themselves give just one model it is still available. -/
def choose (all : List Module) (comparing := false) : Err Choice := do
  for m in all do
    if (all.filter (·.name == m.name)).length > 1 then fail m.pos s!"module {m.name} appears twice"
    if let some s := m.of then
      let some spec := all.find? (·.name == s) | fail m.pos s!"{m.name} refers to {s}, which was not given"
      unless spec.role == .spec do fail m.pos s!"{m.name} fills {s}, which is not a Spec"
  let mut keep := []
  let mut rest := []
  let mut unavailable := []
  let mut pending := []
  let mut holes := []
  for s in all.filter (·.role == .spec) do
    let parts := all.filter (·.of == some s.name)
    let want ← s.adoption.mapM (term s)
    validate all s parts want
    holes := holes ++ parts.flatMap (missing s)
    -- Without the first projection the proof cannot be elaborated. Keep
    -- checking its header and declarations above, never link it on its own.
    let cs := (candidates parts).filter fun c => c.impl.all fun x => parts.any (·.name == x)
    let only := match cs with | [c] => some c | _ => none
    let mut chosen := only
    if let some c := want then
      if !comparing then
        chosen := some c
        if let some p := c.proof.filter (·.startsWith "?") then
          pending := pending ++ [(s.name,s!"{p} : {proofType s.name c.impl}")]
          chosen := some {c with proof := none}
        let absent := c.names.filter fun x => !x.startsWith "?" && !parts.any (·.name == x)
        unless absent.isEmpty do
          unavailable := unavailable ++ [(s.name,s!"{s.name} needs {", ".intercalate absent}, which was not given")]
          chosen := none
    if chosen.isNone && cs.length > 1 && !unavailable.any (·.1 == s.name) then
      let names := (cs.map Candidate.show).mergeSort (· ≤ ·)
      unavailable := unavailable ++ [(s.name,s!"{s.name} can be {" or ".intercalate names}; choose one in the Spec header")]
    keep := keep ++ chosen.toList.flatMap Candidate.names
    for c in cs do
      if chosen != some c then
        rest := rest ++ [(s.name,c.names)]
  unless holes.isEmpty do throw ("unfinished\n" ++ "\n".intercalate holes)
  let program := project all keep
  let others := rest.map fun (spec,names) =>
    let ms := project all ((keep.filter fun x => !all.any fun m => m.name == x && m.of == some spec) ++ names)
    let seen := reach ms names
    ms.filter fun m => seen.contains m.name
  return {program,others,unavailable,pending}

def Choice.blocked (c : Choice) (names : List String) : Option String :=
  let seen := reach c.program names
  (c.unavailable.find? (fun (s,_) => seen.contains s)).map Prod.snd

/-- An open interface can be checked on its own. Link only the modules that
do not depend on an unresolved choice. -/
def Choice.forCheck (c : Choice) : List Module × List (List Module) := Id.run do
  if c.unavailable.isEmpty || c.program.all (·.of.isNone) then return (c.program,c.others)
  let ready := c.program.filter fun m => (c.blocked [m.name]).isNone
  let open_ := c.program.filter (·.of.isNone)
  -- Check blocked fillers against open imports too, without trying to link.
  let jobs := if ready.any (·.of.isSome) then (ready,open_ :: c.others) else (open_,c.others)
  if c.program.any (fun m => m.of.isSome && !ready.any (·.name == m.name)) then
    return (jobs.1,c.program :: jobs.2)
  return jobs

/-- Why a declared function cannot run in the selected program. -/
def unready (all : List Module) (c : Choice) (f : String) : Option String := do
  let home := if (f.splitOn ".").length > 1 then (f.splitOn ".").headD "" else ""
  let homes := fun (ms : List Module) => ms.filter fun n =>
    (home == "" || home == n.name) && (itemOf n (lastName f)).any fun i => i matches .fn ..
  match homes c.program with
  | [] =>
    let n ← (homes all).head?
    let s ← n.of
    return (c.unavailable.lookup s).getD s!"{f} is in {n.name}, which was not adopted for {s}"
  | hs => c.blocked (hs.map (·.name))

/-- A dependency left open by selection prevents linking. Check all the
parts in their own scopes in that case. No such world is used for execution. -/
def inspect (c : Choice) (ms : List Module) : Err Unit := do
  -- An Impl inspected on its own owes operations, never a proof. Missing
  -- declarations of an actual Proof were reported before projection.
  let open_ := c.unavailable.map Prod.fst ++ ms.filterMap fun m =>
    if m.role == .impl && !ms.any (·.via == some m.name) then m.of else none
  let delegated := fun (key : String) => open_.any fun s => key.startsWith (s ++ ".")
  if (openHoles ms).any (delegated ·.2) then
    let parts ← splitParts (oneName ms)
    let owed := (parts.flatMap Part.owes).filter (!Requirements.delegated delegated ·)
    unless owed.isEmpty do throw ("unfinished\n" ++ "\n".intercalate (owed.map Hole.show))
  else
    discard <| certify build ms

def decided (all : List Module) (comparing := false) : Err (List Module) := do
  let c ← choose all comparing
  let (program,others) := c.forCheck
  for ms in others do inspect c ms
  unless comparing do
    if let (_,why)::_ := c.unavailable then throw why
  return program
end Surface.Choose
