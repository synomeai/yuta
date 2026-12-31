import Lean
import Yuta.Kernel.DataRules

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
      unless [`Yuta.Kernel.Syntax, `Yuta.Kernel.Grades, `Yuta.Kernel.Mode,
              `Yuta.Kernel.Families, `Yuta.Kernel.Paired, `Yuta.Kernel.Reduction, `Yuta.Kernel.Typing,
              `Yuta.Kernel.Induction, `Yuta.Kernel.Terms, `Yuta.Kernel.DataRules].contains m do
        throwError "the rules import {m}"
