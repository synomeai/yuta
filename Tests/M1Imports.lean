import Yuta.Kernel_RequirementReceiver
import Lean
import Yuta.Kernel_RequestAcceptance

-- The receiver must typecheck without loading a proposal engine or a VM.
run_cmd do
  let env ← Lean.getEnv
  for m in env.header.moduleNames do
    let root := m.getRoot
    if root == `Yuta then
      unless [`Yuta.Kernel_RequirementReceiver, `Yuta.Kernel_RequestAcceptance,
              `Yuta.Kernel_Binder, `Yuta.Kernel_Compute, `Yuta.Kernel_Environment,
              `Yuta.Kernel_Families, `Yuta.Kernel_Grades, `Yuta.Kernel_Mode,
              `Yuta.Kernel_Syntax].contains m do
        throwError "unexpected receiver dependency: {m}"
  for n in [`Yuta.Term.Request.solve, `Yuta.Term.derive, `Yuta.Term.Receipt.replay] do
    if env.contains n then throwError "unexpected declaration: {n}"
