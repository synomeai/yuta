import Lean
import Yuta.Kernel_BatchAdmission
import Yuta.Kernel_AdmissionPreservation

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
    ``Yuta.Term.Env.audit, ``Yuta.Term.Env.rebuild, ``Yuta.Term.Env.extend, ``Yuta.Term.registerFamily,
    ``Yuta.Term.infer, ``Yuta.Term.limit, ``Yuta.Term.compute, ``Yuta.Term.computeAt,
    ``Yuta.Term.shareShape, ``Yuta.Term.Binder.validate, ``Yuta.Term.Request.check, ``Yuta.Metatheory.Compute.settled,
    ``Yuta.Decision.Total.infer, ``Yuta.Decision.Total.nf, ``Yuta.Decision.Total.decideType, ``Yuta.Decision.Total.acceptIn, ``Yuta.Decision.Total.accept]
  for root in [``Yuta.Metatheory.NormalForm, ``Yuta.Decision.Total.ValidEnv, ``Yuta.Typing.TypesWith, ``Yuta.Typing.Listed, ``Yuta.Typing.Types, ``Yuta.Decision.Total.Allow, ``Yuta.Decision.Total.Admits, ``Yuta.Decision.Total.Built,
      ``Yuta.Decision.Total.Joint, ``Yuta.Decision.Total.Normalizes, ``Yuta.Decision.Total.Factor, ``Yuta.Decision.Total.BatchOK, ``Yuta.Decision.Total.NamedBatchOK] do
    if let .error msg := checkLayer (← getEnv) blocked [] {} root then throwError msg

-- The old depth-indexed semantics occurs in the accessibility proof.
-- The compiled path is checked separately in labs/tests/m1_audit_paths.py.
run_cmd do
  let blocked := NameSet.ofList [
    ``Yuta.Term.Env.audit, ``Yuta.Term.Env.rebuild, ``Yuta.Term.Env.extend, ``Yuta.Term.registerFamily,
    ``Yuta.Term.infer, ``Yuta.Term.limit, ``Yuta.Term.compute, ``Yuta.Term.Binder.validate,
    ``Yuta.Term.Request.check, ``Yuta.Decision.Total.accept]
  for root in [``Yuta.Decision.Total.normalizeIn, ``Yuta.Decision.Total.normalizeTyped, ``Yuta.Decision.Total.audit, ``Yuta.Decision.Total.accepts, ``Yuta.Decision.Total.addFamily,
      ``Yuta.Decision.Total.addGlobal, ``Yuta.Decision.Total.checkIn, ``Yuta.Decision.Total.checkBatch, ``Yuta.Decision.Total.checkBatchIn, ``Yuta.Decision.Total.checkNamed] do
    if let .error msg := checkLayer (← getEnv) blocked [] {} root then throwError msg
  if let .ok _ := checkLayer (← getEnv) blocked [] {} ``Yuta.Decision.Total.admitIn then
    throwError "the bounded prerequisite of admitIn must be detected"
