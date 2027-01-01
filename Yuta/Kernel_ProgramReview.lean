import Yuta.Kernel_ProgramMachine
import Yuta.Kernel_NormalizationReplay

namespace Yuta.ProgramEvaluation
open Yuta.Term Yuta.Observation

-- Regression: a reusable program exchanges both children at every fork.
-- Compare to the independent source evaluator and exercise malformed views.
private def recursiveTest : E Unit := do
  let a := Expr.fam "Tree" []
  let leaf := Expr.intro "Tree" 0 []
  let fork := fun x y => Expr.intro "Tree" 1 [x,y]
  let row : Row := ⟨[.child lin [],.child lin []],[]⟩
  let d ← declare {} "Tree" ⟨[],[⟨[],[]⟩,row]⟩
  let m := Expr.lam .many .index a a
  let route := [true,true]
  let s ← branchScope "Tree" row route m
  let branch := s.abstractBody (fork (.var 0) (.var 2))
  let t := Expr.lam .many lin a (.elim "Tree" [[],route] m [leaf,branch] (.var 0))
  Request.check ⟨[],.pi .many lin a a⟩ d t
  let c ← compile d 32 t
  let x := fork (fork leaf leaf) leaf
  let y := fork leaf x
  for input in [leaf,x,y,fork x y] do
    let v ← payload d 32 input
    let ref ← observe d a (.app t input) 128
    unless (← run c 32 v) == ref do throw "recursive dispatch"
  let .error "execution budget exhausted" := run c 2 (← payload d 32 y) | throw "budget"
  let .error "wrong family" := run c 8 (.node "Other" 0 []) | throw "family"
  let .error "unknown tag" := run c 8 (.node "Tree" 2 []) | throw "tag"
  let .error "field arity" := run c 8 (.node "Tree" 1 []) | throw "arity"
  let .error "compilation budget" := compile d 1 t | throw "generation exhausted"
  let .error "dead or missing slot" := gen d 32 [false] (.var 0) | throw "erasure"

#guard recursiveTest.isOk
end Yuta.ProgramEvaluation
