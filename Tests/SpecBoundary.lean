import Lean
import Yuta.Kernel_DataRules

-- What "accepted" means is stated without the checker. The whole import closure
-- of the rules is the syntax of terms, the algebra of uses and the declarative rules,
-- so no rule can mention how a type is computed or decided.
open Lean in
run_cmd do
  let env ← getEnv
  for n in [``Yuta.Admission.Copyable,``Yuta.Admission.ItemOK,``Yuta.Admission.Built,``Yuta.Admission.TermOK,``Yuta.Admission.Tabled] do
    unless env.contains n do throwError "missing rule {n}"
  for m in env.header.moduleNames do
    if m.getRoot == `Yuta then
      unless [`Yuta.Kernel_Syntax, `Yuta.Kernel_Grades, `Yuta.Kernel_Mode,
              `Yuta.Kernel_Families, `Yuta.Kernel_Paired, `Yuta.Kernel_Reduction, `Yuta.Kernel_Typing,
              `Yuta.Kernel_Induction, `Yuta.Kernel_Terms, `Yuta.Kernel_DataRules].contains m do
        throwError "the rules import {m}"
