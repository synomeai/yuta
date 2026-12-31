import research.RequirementReceiver
import Lean
import research.RequestAcceptance

-- The receiver must typecheck without loading a proposal engine or a VM.
run_cmd do
  let env ← Lean.getEnv
  for m in env.header.moduleNames do
    let root := m.getRoot
    if root == `research || root == `Yuta then
      unless [`research.RequirementReceiver, `research.RequestAcceptance,
              `Yuta.Kernel.Binder, `Yuta.Kernel.Compute, `Yuta.Kernel.Environment,
              `Yuta.Kernel.Families, `Yuta.Kernel.Grades, `Yuta.Kernel.Mode,
              `Yuta.Kernel.Syntax].contains m do
        throwError "unexpected receiver dependency: {m}"
  for n in [`Yuta.Term.Request.solve, `Yuta.Term.derive, `Yuta.Term.Receipt.replay] do
    if env.contains n then throwError "unexpected declaration: {n}"
