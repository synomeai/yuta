import Lean
import research.CheckerTotalBatch
import research.CheckerTotalPreservation

open Lean

-- Follow definitions and inductive constructor types, including auxiliary
-- definitions generated for recursive functions. Proof bodies are irrelevant.
private partial def checkLayer (env : Environment) (blocked : NameSet) (path : List Name)
    (seen : NameSet) (n : Name) : Except String NameSet := do
  if blocked.contains n then
    throw s!"L1 depends on a checker: {(n :: path).reverse}"
  if seen.contains n then return seen
  let mut seen := seen.insert n
  let some info := env.find? n | return seen
  let deps := if info.isTheorem then info.type.getUsedConstantsAsSet else info.getUsedConstantsAsSet
  for dep in deps do
    seen ← checkLayer env blocked (n :: path) seen dep
  return seen

run_cmd do
  let blocked := NameSet.ofList [
    ``UK2.Env.audit, ``UK2.Env.rebuild, ``UK2.Env.extend, ``UK2.registerFamily,
    ``UK2.infer, ``UK2.limit, ``UK2.compute, ``UK2.computeAt,
    ``UK2.shareShape, ``UK2.Binder.validate, ``UK2.Request.check, ``UK3.Compute.settled,
    ``M1.Total.infer, ``M1.Total.nf, ``M1.Total.decideType, ``M1.Total.acceptIn, ``M1.Total.accept]
  for root in [``UK3.NormalForm, ``M1.Total.ValidEnv, ``UK3.Judges, ``M1.Total.Allow, ``M1.Total.Admits, ``M1.Total.Built,
      ``M1.Total.Unified, ``M1.Total.Normalizes, ``M1.Total.Factor, ``M1.Total.BatchOK, ``M1.Total.NamedBatchOK] do
    if let .error msg := checkLayer (← getEnv) blocked [] {} root then throwError msg

-- The old depth-indexed semantics occurs in the accessibility proof.
-- The compiled path is checked separately in research/scripts/checker/m1_audit_paths.py.
run_cmd do
  let blocked := NameSet.ofList [
    ``UK2.Env.audit, ``UK2.Env.rebuild, ``UK2.Env.extend, ``UK2.registerFamily,
    ``UK2.infer, ``UK2.limit, ``UK2.compute, ``UK2.Binder.validate,
    ``UK2.Request.check, ``M1.Total.accept]
  for root in [``M1.Total.normalizeIn, ``M1.Total.normalizeTyped, ``M1.Total.audit, ``M1.Total.accepts, ``M1.Total.addFamily,
      ``M1.Total.addGlobal, ``M1.Total.checkIn, ``M1.Total.checkBatch, ``M1.Total.checkBatchIn, ``M1.Total.checkNamed] do
    if let .error msg := checkLayer (← getEnv) blocked [] {} root then throwError msg
  if let .ok _ := checkLayer (← getEnv) blocked [] {} ``M1.Total.admitIn then
    throwError "the bounded prerequisite of admitIn must be detected"
