import research.UK35.Execution
import research.UK35.Bridge
import research.UK2.Bridge
import research.UK35.Incremental
import research.UK35.Reuse

namespace UK35.Pipeline
open UK2 YutaLang.Rows YutaLang.Laws
open Std.Internal.Parsec Std.Internal.Parsec.String

-- Neither a source-only project nor one with pending proof obligations
-- supplies these two checks. All laws are revalidated on every new build.
structure Verified (spec impl : String) (proof : Option String) where
  project : UK35.Bridge.Project
  contract : Contract
  parsed : readSpec spec = .ok contract
  resolved : UK35.Bridge.verify spec impl proof = .ok project
  equations : mismatches project.env project.product contract = .ok []

def verifyProject (spec impl : String) (proof : Option String) :
    UK2.E (Verified spec impl proof) :=
  match h : readSpec spec with
  | .error e => .error e
  | .ok s =>
    match r : UK35.Bridge.verify spec impl proof with
    | .error e => .error e
    | .ok p =>
      match m : mismatches p.env p.product s with
      | .error e => .error e
      | .ok [] => .ok ⟨p,s,h,r,m⟩
      | .ok xs => .error s!"failed symbolic equations: {xs}"

-- Linking is a receiver decision. Invoke it on the current request before
-- looking in the cache. The theorem is independent of the receiver's error type.
open Incremental in
def afterLink {d : Env} {ε α : Type} (check : Unit → Except ε α)
    (old : List (Row d)) (e : Env) (jobs : List Job) : Except ε (List (Row e)) := do
  discard (check ())
  return update e old jobs

open Incremental in
theorem afterLinkEq {d : Env} {ε α : Type} (check : Unit → Except ε α)
    (old : List (Row d)) (e : Env) (jobs : List Job) :
    (afterLink check old e jobs).map (List.map Row.outcome) =
      (check ()).map (fun _ => clean e jobs) := by
  unfold afterLink
  cases h : check () with
  | error => rfl
  | ok => exact congrArg Except.ok (exactBuild e old jobs)

#print axioms afterLinkEq
end UK35.Pipeline
