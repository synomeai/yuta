import Lean
import Yuta.Surface_Main

-- Check the entire transitive import closure, including unused declarations.
-- A proof module importing the legacy evaluator would also pull it into yuta.
run_cmd do
  let env ← Lean.getEnv
  unless env.contains ``Yuta.Term.computeAt do throwError "missing kernel evaluator"
  if env.contains `Yuta.Term.norm then throwError "Surface imports the legacy normalizer"

namespace Tests.NormalizerBoundary
open Yuta.Term Expr

-- Raw conversion must keep its explicit failure mode. Never retry this term.
private def delta := lam .once lin (.univ 0) (app (var 0) (var 0))
example : computeAt 6 (app delta delta) = .error conversionExhausted := by rfl

-- A beta step can discard an argument before evaluating it. The bounded
-- call-by-value evaluator must still visit the argument.
private def idTy := lam .once lin (.univ 1) (var 0)
private def dropArg := app (lam .many .index (.univ 1) (.univ 0)) (app idTy (.univ 0))
example : step dropArg = some (.univ 0) := by simp [dropArg,step,subst,mapVars]
example : computeAt 2 dropArg = .error conversionExhausted := by rfl
example : computeAt 3 dropArg = .ok (.univ 0) := by rfl
end Tests.NormalizerBoundary
