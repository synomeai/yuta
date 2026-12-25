import YutaLang.Replay
import Lean.Data.Json

/- B4.5. Two receiver-selected snapshots. Compare *named* finite row values,
   not ordinal tags. This command never changes a basis or trusts cached success. -/
namespace YutaLang.Compare
open Rows Replay
open Lean (Json toJson)
open Std.Internal.Parsec Std.Internal.Parsec.String

structure Snapshot where
  spec : String
  impl : String
  proof : String
  dep : String
  code : String
  evidence : String
  inputs : Option String

def read (dir : System.FilePath) (inputs : Option String) : IO Snapshot := do
  let lib := dir / "Library"
  return ⟨← IO.FS.readFile (dir / "Spec.yuta"), ← IO.FS.readFile (dir / "Impl.yuta"),
    ← IO.FS.readFile (dir / "Proof.yuta"), ← IO.FS.readFile (lib / "Spec.yuta"),
    ← IO.FS.readFile (lib / "Impl.yuta"), ← IO.FS.readFile (lib / "Proof.yuta"),
    ← inputs.mapM (fun path => IO.FS.readFile path)⟩

structure Basis where
  task : Task
  enabled : Array Bool
  sorted : Array Bool
  bags : Array (List Nat)

private def basis (s : Snapshot) : E Basis := do
  let t ← prepare s.spec (UK35.Bridge.verify s.dep s.code (some s.evidence))
  let mut enabled := t.dom.texts.map fun _ => true
  if let some raw := s.inputs then
    let xs : List String ← Lean.fromJson? (← Json.parse raw)
    unique "input" xs
    for x in xs do
      unless t.dom.texts.contains x do throw s!"unknown input {x}"
    enabled := t.dom.texts.map xs.contains
  return ⟨t,enabled,(Array.range t.dom.texts.size).map (ordered t),
    t.dom.values.map fun v => v.mergeSort⟩

private def allowed (b : Basis) (i j : Nat) : Bool :=
  !b.enabled[i]! || (b.sorted[j]! && (!b.task.conserve || b.bags[i]! == b.bags[j]!))

private def pair (a : Basis) (i j : Nat) : Json :=
  Json.mkObj [("input",toJson a.task.dom.texts[i]!),("output",toJson a.task.dom.texts[j]!)]

-- Compare only after validating a common external vocabulary.
private def correspondence (a b : Task) : E (Array Nat) := do
  let x := a.target
  let y := b.target
  unless x.owner == y.owner && x.source == y.source && x.sig.fn == y.sig.fn &&
      x.sig.input == y.sig.input && x.sig.output == y.sig.output do
    throw "incomparable: entry or referenced interface changed"
  let ids := a.dom.texts.map b.dom.texts.idxOf
  unless ids.size == b.dom.texts.size && ids.all (· < ids.size) &&
      ids.toList.eraseDups.length == ids.size do
    throw "incomparable: no common named row domain"
  return ids

private def diff (a b : Basis) (ids : Array Nat) : Json := Id.run do
  let mut lost := 0
  let mut added := 0
  let mut firstLost := Json.null
  let mut firstAdded := Json.null
  let mut removedInputs := #[]
  let mut addedInputs := #[]
  let mut emptyOld := #[]
  let mut emptyNew := #[]
  for i in [:ids.size] do
    let name := a.task.dom.texts[i]!
    if a.enabled[i]! && !b.enabled[ids[i]!]! then removedInputs := removedInputs.push name
    if !a.enabled[i]! && b.enabled[ids[i]!]! then addedInputs := addedInputs.push name
    let mut anyOld := false
    let mut anyNew := false
    for j in [:ids.size] do
      let old := allowed a i j
      let new := allowed b ids[i]! ids[j]!
      anyOld := anyOld || old
      anyNew := anyNew || new
      if old && !new then
        if lost == 0 then firstLost := pair a i j
        lost := lost+1
      if new && !old then
        if added == 0 then firstAdded := pair a i j
        added := added+1
    if !anyOld then emptyOld := emptyOld.push name
    if !anyNew then emptyNew := emptyNew.push name
  let kind := if lost == 0 then (if added == 0 then "equivalent" else "weaker")
              else if added == 0 then "stronger" else "incomparable"
  return Json.mkObj [("relation",toJson kind),("oldOnly",toJson lost),("newOnly",toJson added),
    ("lostExample",firstLost),("addedExample",firstAdded),
    ("oldToNew",toJson (lost == 0)),("newToOld",toJson (added == 0)),
    ("removedInputs",toJson removedInputs),("addedInputs",toJson addedInputs),
    ("oldNoOutput",toJson emptyOld),("newNoOutput",toJson emptyNew)]

-- In the shared named value space, can the source contract justify each
-- destination obligation separately? The new certificate is a different issue.
private def transfers (src dst : Basis) (ids : Array Nat) : Json := Id.run do
  let mut results := #[]
  for (name,claim) in dst.task.target.laws do
    let mut failure := Json.null
    let mut found := false
    for i in [:ids.size] do
      if !dst.enabled[ids[i]!]! then continue
      for j in [:ids.size] do
        if !allowed src i j then continue
        let a := ids[i]!
        let b := ids[j]!
        let ok := match claim with
          | .permutation => dst.bags[a]! == dst.bags[b]!
          | .le x y => decide (dst.task.dom.values[b]![x]! ≤ dst.task.dom.values[b]![y]!)
        if !ok then
          found := true
          failure := pair src i j
          break
      if found then break
    results := results.push (Json.mkObj [("law",toJson name),("implied",toJson (!found)),
      ("counterexample",failure)])
  return .arr results

private def runTable (t : Task) (src proof : String) : E Rule := do
  let p ← Replay.verify t src proof
  transition t.dom p t.target.sig.fn

private def status (msg : String) :=
  if msg.contains "budget" || msg.contains "exhausted" || msg.contains "undecided" ||
     msg.contains "unresolved:" then "unknown" else "rejected"

private def verdict {α : Type} : E α → Json
  | .ok _ => Json.mkObj [("status",toJson "verified")]
  | .error e => Json.mkObj [("status",toJson (status e)),("detail",toJson e)]

-- Reuse the derivation steps but bind discharge to the destination law list.
-- This does not prove anything until Replay.verify succeeds again.
private def adapt (src dst : Task) (s : Snapshot) : E String := do
  let old := src.target
  let f ← (ws *> Laws.implP ⟨old.owner,[],[old.sig],[]⟩ <* eof).run s.impl
  let steps ← (ws *> Replay.proofP old f.impl <* eof).run s.proof
  let header := "Proof Replayed : Spec." ++ dst.target.owner ++ " for Impl." ++ f.impl
  let body := String.join (steps.map fun (n,k) => s!"apply {n}({k}); ")
  let laws := String.intercalate ", " (dst.target.laws.map Prod.fst)
  let proof := header ++ " { fn " ++ dst.target.sig.fn ++ " { " ++ body ++
    "discharge(" ++ laws ++ "); } }"
  let _ ← Replay.verify dst s.impl proof
  return proof

private def violations (old : Basis) (new : Task) (ids : Array Nat) (table : Rule) : Nat × Json := Id.run do
  let mut failures := 0
  let mut witness := Json.null
  for i in [:ids.size] do
    let out := new.dom.texts[table.table[ids[i]!]!]!
    let j := old.task.dom.texts.idxOf out
    if !allowed old i j then
      if failures == 0 then witness := pair old i j
      failures := failures+1
  return (failures,witness)

private def against (old : Basis) (new : Task) (ids : Array Nat) (table : Rule) : Json :=
  let (failures,witness) := violations old new ids table
  Json.mkObj [("failures",toJson failures),("example",witness)]

-- Only expose an output from the very transition table audited against the
-- receiver. No caller-selected subset, reread of files or fallback to old code.
def exchange (old new : Snapshot) (request : Option (String × String)) :
    E (Option String) := do
  if old.inputs.isSome || new.inputs.isSome then throw "exchange requires the full domain"
  let a ← (basis old).mapError ("current: " ++ ·)
  let b ← (basis new).mapError ("candidate: " ++ ·)
  let ids ← correspondence a.task b.task
  let _ ← (runTable a.task old.impl old.proof).mapError ("current: " ++ ·)
  let table ← (runTable b.task new.impl new.proof).mapError ("candidate: " ++ ·)
  let (count,first) := violations a b.task ids table
  if count != 0 then throw s!"receiver violations: {count}, first: {first.compress}"
  let some (name,x) := request | return none
  unless name == table.name do throw "unknown linked entry"
  let some i := b.task.dom.texts.findIdx? (· == x) | throw "unknown named input"
  return some b.task.dom.texts[table.table[i]!]!

-- Compare all named inputs even if the comparison assumptions are narrower.
private def behavior (a b : Task) (ids : Array Nat) (x y : Rule) : Json := Id.run do
  let mut changes := 0
  let mut sample := Json.null
  for i in [:ids.size] do
    let old := a.dom.texts[x.table[i]!]!
    let new := b.dom.texts[y.table[ids[i]!]!]!
    if old != new then
      if changes == 0 then
        sample := Json.mkObj [("input",toJson a.dom.texts[i]!),("old",toJson old),("new",toJson new)]
      changes := changes+1
  return Json.mkObj [("changedOutputs",toJson changes),("example",sample)]

private def changedRules (a b : Task) (ids : Array Nat) : List String := Id.run do
  let mut result := []
  for x in a.rules do
    match b.rules.find? (·.name == x.name) with
    | none => result := x.name :: result
    | some y =>
      if (List.range ids.size).any (fun i => ids[x.table[i]!]! != y.table[ids[i]!]!) then
        result := x.name :: result
  for y in b.rules do
    if !a.rules.any (·.name == y.name) then result := y.name :: result
  return result.reverse

def compare (old new : Snapshot) : E Json := do
  let a ← (basis old).mapError ("old: " ++ ·)
  let b ← (basis new).mapError ("new: " ++ ·)
  let ids ← correspondence a.task b.task
  let oldRun := runTable a.task old.impl old.proof
  let newRun := runTable b.task new.impl new.proof
  let repaired := oldRun.bind fun _ => adapt a.task b.task old
  let checks := [("entry",old.spec != new.spec),("dependency",old.dep != new.dep),
    ("dependencyImpl",old.code != new.code),("dependencyProof",old.evidence != new.evidence),
    ("implementation",old.impl != new.impl),("proof",old.proof != new.proof)]
  let back ← correspondence b.task a.task
  return Json.mkObj [
    ("status",toJson "compared"),("changedSources",toJson (checks.filter (·.2) |>.map Prod.fst)),
    ("changedOperations",toJson (changedRules a.task b.task ids)),
    ("behavior",match oldRun,newRun with
      | .ok x,.ok y => behavior a.task b.task ids x y
      | _,_ => Json.null),
    ("oldJustifiesNew",transfers a b ids),("newJustifiesOld",transfers b a back),
    ("contract",diff a b ids),("old",verdict oldRun),("new",verdict newRun),
    ("oldPairOnNew",verdict (Replay.verify b.task old.impl old.proof)),
    ("oldProofOnNewImpl",verdict (Replay.verify b.task new.impl old.proof)),
    ("newPairOnOld",verdict (Replay.verify a.task new.impl new.proof)),
    ("oldStepsOnNew",if oldRun.isOk then verdict repaired else Json.null),
    ("adaptedProof",toJson repaired.toOption),
    ("newLinkedAgainstOld",newRun.toOption.map (against a b.task ids) |>.getD Json.null),
    ("oldLinkedAgainstNew",oldRun.toOption.map (against b a.task back) |>.getD Json.null)]

def cli (args : List String) : IO UInt32 := do
  let old::new::flags := args | IO.eprintln "expected OLD NEW"; return 2
  let mut x := none
  let mut y := none
  let mut rest := flags
  while !rest.isEmpty do
    match rest with
    | "--old-inputs"::path::more =>
      if x.isSome then return 2
      x := some path
      rest := more
    | "--new-inputs"::path::more =>
      if y.isSome then return 2
      y := some path
      rest := more
    | _ => return 2
  try
    match compare (← read old x) (← read new y) with
    | .ok j => IO.println j.compress; return 0
    | .error e =>
      let kind := if e.startsWith "incomparable:" then "unsupported" else status e
      IO.println (Json.mkObj [("status",toJson kind),("detail",toJson e)]).compress
      return if kind == "unknown" then 3 else 1
  catch e =>
    IO.println (Json.mkObj [("status",toJson "io"),("detail",toJson e.toString)]).compress
    return 1
end YutaLang.Compare
