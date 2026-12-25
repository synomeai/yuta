import research.UK35.Execution
import research.UK35.Bridge
import research.UK2.Bridge
import research.UK35.Incremental
import research.UK35.Reuse

namespace UK35.Pipeline
open UK2 YutaLang.Rows YutaLang.Laws
open Std.Internal.Parsec Std.Internal.Parsec.String

structure Equation (d : Env) (g : Ctx) (a t u : UK2.Expr) : Type where
  source : Request.check ⟨g,a⟩ d t = .ok ()
  target : Request.check ⟨g,a⟩ d u = .ok ()
  reduces : norm 512 (expanded d t) = .ok u

-- Both sides spend the same linear frame separately, as alternatives.
-- A timeout or a type error must never be counted as a law mismatch.
def compareLaw (d : Env) (g : Ctx) (a t u : UK2.Expr) :
    UK2.E (Option (Equation d g a t u)) := do
  match h : Request.check ⟨g,a⟩ d t with
  | .error err => throw err
  | .ok _ =>
    match k : Request.check ⟨g,a⟩ d u with
    | .error err => throw err
    | .ok _ =>
      match r : norm 512 (expanded d t) with
      | .error err => throw err
      | .ok v =>
        if eq : (v == u) = true then
          return some ⟨h,k,(Expr.eqb_iff v u).mp eq ▸ r⟩
        return none

def mismatches (d : Env) (project : YutaLang.Rows.Project) (spec : Contract) :
    UK2.E (List String) := do
  let names := project.families.flatMap Family.names ++ spec.sigs.map (·.fn)
  let mut failed := []
  for goal in ← goals spec do
    let op ← lookup project.library goal.fn
    let vs ← variables names op.dom goal.input
    unless vs.map Prod.fst == goal.vars do throw "variable ordering"
    let g : Ctx := vs.map fun x => ⟨lin,UK2.Bridge.ty x.2⟩
    let a := UK2.Bridge.ty op.cod
    let t := UK2.Expr.app (.global goal.fn) (← encode vs 64 op.dom goal.input)
    let u ← encode vs 64 op.cod goal.output
    if (← compareLaw d g a t u).isNone then failed := goal.law :: failed
  return failed.reverse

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
