import research.UK35.Pipeline
import research.UK4.Driver
import Tests.B60

namespace UK4.Review
open UK2 UK35.Pipeline

def ring (src : String) : E Nat := do
  let spec := include_str "../../Examples/B60/Spec.yuta"
  let proof := include_str "../../Examples/B60/Proof.yuta"
  let verified ← verifyProject spec src (some proof)
  let p := verified.project
  unless verified.contract.laws.length == 12 do throw "law coverage"
  let a ← prepare p "step"
  let .elim .. := a.code | throw "no dynamic dispatch"
  if (prepare p "take").isOk then throw "private export"
  let .error "compilation budget" := prepare p "step" 0 | throw "masked compilation error"
  let .error "execution budget exhausted" := a.invoke "Pop(Empty0)" 0 | throw "masked VM error"
  let .error _ := a.invoke "Pop(A)" | throw "ill-typed request"
  let bad := src.replace "Taken(One0(a), b)" "Taken(One0(b), a)"
  if (UK35.Bridge.verify spec bad (some proof)).isOk then throw "stale proof accepted"
  B60.transitionsWith fun req want => do
    B60.compare p.product req want
    let actual ← a.invoke req
    unless actual == want do throw s!"{req} returned {actual}, expected {want}"

def examples : E Unit := do
  let f ← YutaLang.Rows.parseRows (include_str "../../Examples/B26/Convert.yuta")
  let p ← UK35.Bridge.compile f
  let code ← prepare p "convert"
  for (x,y) in [("Nil","Empty"),("Cons(On,Nil)","Push(Empty, On)"),
                ("Cons(On,Cons(Off,Nil))","Push(Push(Empty, Off), On)")] do
    unless (← code.invoke x) == y do throw "recursive output"
  let whole := "Spec S { inductive Bit { A; B; } inductive Pair { Both(Bit, Bit); }
    fn reuse keep(linear x: Pair): Pair; law id : keep(Both(x,y)) = Both(x,y); }
    "
  let impl := "Impl I : Spec.S { fn keep(z) { case z { Both(_,_) => z; } } }"
  let verified ← verifyProject whole impl (some "Proof T : Spec.S for Impl.I { fn id { whole Both(x,y); } }")
  let keep ← prepare verified.project "keep"
  unless (← keep.invoke "Both(A,B)") == "Both(A, B)" do throw "whole alias"
  let nested ← YutaLang.Rows.parseRows ((whole.splitOn "law id").head! ++ "}
    Impl I : Spec.S { fn keep(z) { case z { Both(_,A) => z; Both(_,B) => z; } } }")
  let k ← prepare (← UK35.Bridge.compile nested) "keep"
  unless (← k.invoke "Both(B,A)") == "Both(B, A)" do throw "nested whole alias"

def regression : IO Unit := do
  for (name,src) in [("B60",include_str "../../Examples/B60/Impl.yuta"),
                      ("B61",include_str "../../Examples/B61/Impl.yuta")] do
    let n ← IO.ofExcept (ring src)
    IO.println s!"{name}: 12 laws, one compiled function, {n} dynamic transitions, no fallback"
  IO.ofExcept examples
  IO.println "Fold and whole-input reconstruction passed"
#eval regression
end UK4.Review

namespace UK4
open UK2 UK25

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
end UK4
