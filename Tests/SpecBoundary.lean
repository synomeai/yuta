import Lean
import Yuta.Kernel.Spec.Data

-- What "accepted" means is stated without the checker. The whole import closure
-- of the rules is the syntax of terms, the algebra of uses and `Spec` itself,
-- so no rule can mention how a type is computed or decided.
open Lean in
run_cmd do
  let env ← getEnv
  for n in [``OneContext.Copyable,``OneContext.ItemOK,``OneContext.Built,``OneContext.TermOK,``OneContext.Tabled] do
    unless env.contains n do throwError "missing rule {n}"
  for m in env.header.moduleNames do
    if m.getRoot == `Yuta then
      unless m == `Yuta.Kernel.UK2.Syntax || (`Yuta.Kernel.Usage).isPrefixOf m || (`Yuta.Kernel.Spec).isPrefixOf m do
        throwError "the rules import {m}"
