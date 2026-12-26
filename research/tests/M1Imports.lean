import research.M1.Receiver
import Lean
import research.kernel.UK2.Acceptance

-- The receiver must typecheck without loading a proposal engine or a VM.
run_cmd do
  let env ← Lean.getEnv
  for m in env.header.moduleNames do
    let root := m.getRoot
    if root == `research || root == `YutaUsage || root == `YutaCore ||
        root == `YutaCheck || root == `YutaRun || root == `YutaLang ||
        root == `YutaGen || root == `YutaLink then
      unless [`research.M1.Receiver, `research.UK2.Acceptance, `research.UK2.Check, `research.kernel.UK2.Acceptance, `research.kernel.UK2.Request,
          `research.UK2.Binder, `research.UK2.Compute, `research.UK2.Syntax, `YutaUsage.Grades,
          `YutaUsage.Mode].contains m do
        throwError "unexpected receiver dependency: {m}"
  for n in [`UK2.Request.solve, `UK2.derive, `UK2.Receipt.replay] do
    if env.contains n then throwError "unexpected declaration: {n}"
