import research.ResourceSeparation
import research.AdmissionPreservation

namespace Yuta.Decision.Total.SeparationTests
open Yuta.Term Yuta.Metatheory YutaUsage

private def output (i : Nat) : Expr × Expr :=
  let a := Expr.univ 1
  let s := Expr.sigma (.pass .erased) lin a a
  match i with
  | 0 => (a,.univ 0)
  | 1 => (a,.var 0)
  | 2 => (a,.var 1)
  | n+3 => (s,.pack s (.var n) (.univ 0))

private def trials : E Nat := do
  let ms : List Mode := [.index,lin,.pass .erased,.pass .reuse,.pass .ghostReuse]
  let mut n := 0
  for l in ms do
    for r in ms do
      let g : Ctx := [⟨l,.univ 1⟩,⟨r,.univ 1⟩]
      for i in [:5] do
        let (a,x) := output i
        let some p := prepare empty g [a] [x] | throw "unexpected local failure"
        for j in [:5] do
          let (b,y) := output j
          let some q := prepare empty g [b] [y] | throw "unexpected sibling failure"
          let whole := checkBatch {} g [a,b] [x,y]
          unless finishBatch p [b] [y] == whole && finishBatch (p.join q) [] [] == whole do
            throw s!"different completion at {i} {j}"
          n := n+1
  let some e := prepare empty [] [] [] | throw "missing empty prefix"
  if finishBatch e [] [] then throw "empty public batch"
  if (prepare empty [] [.univ 1] []).isSome then throw "missing submission"
  return n

-- f x evaluates its linear inputs now. Wrapping it in a reusable lambda
-- captures both. Compare the same type and the inactive bill at both slots.
private def captureTrial : E Unit := do
  let a := Expr.univ 1
  let b := Expr.pi .many .index (.univ 0) a
  let g : Ctx := [⟨lin,a⟩,⟨lin,.pi .once lin a b⟩]
  let now := Expr.app (.var 1) (.var 0)
  let later := Expr.lam .many .index (.univ 0) (.app (.app (.var 2) (.var 1)) (.var 0))
  let v := builtEmpty.foundation.ready
  for t in [now,later] do
    let .isTrue w := frameR v g | throw "context"
    let .isTrue ty := typeR v w.1 b | throw "result type"
    let some u := (claimR v w.1 ty.1 false t).run | throw "no inactive bill"
    for i in [:2] do
      for c in [0,1] do
        unless (u i).get c == 1 do throw "different bill"
  unless accepts {} ⟨g,b⟩ now && !accepts {} ⟨g,b⟩ later do throw "capture check"

#eval show IO Unit from do
  let n ← IO.ofExcept trials
  unless n == 625 do throw (IO.userError "matrix size")
  IO.ofExcept captureTrial
  IO.println s!"Phase B: {n} staged and direct completions, prefix controls and capture test passed"
end Yuta.Decision.Total.SeparationTests
