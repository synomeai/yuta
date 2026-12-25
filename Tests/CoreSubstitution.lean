import YutaCore.Substitution

namespace YutaCore.Tests
open YutaUsage

-- No reference to a variable is possible in an empty scope.
example (i : Fin 0) : False := Fin.elim0 i
example : True := by
  fail_if_success have _bad : Term 0 := .var 0
  trivial

-- OfNat for Fin wraps, so raw inputs must go through var?.
example : (2 : Fin 2) = 0 := by rfl
example : Term.var? 0 0 = none := by rfl
example : Term.var? 2 2 = none := by rfl
example : Term.var? 2 1 = some (.var 1) := by rfl

-- The two outer variables are swapped and one of them expands to an
-- application. The replacement's free references must stay free.
def swapExpand : Sub 2 2 := Fin.cases (.app (.var 1) (.var 0)) (fun _ => .var 0)

example : sub swapExpand (.lam .many .index (.var 1) (.app (.var 1) (.var 0))) =
    .lam .many .index (.var 0) (.app (.app (.var 2) (.var 1)) (.var 0)) := by rfl

example : sub swapExpand (.sigma (.pass .erased) (.pass .linear) (.var 1)
    (.app (.var 0) (.var 1))) =
    .sigma (.pass .erased) (.pass .linear) (.var 0)
      (.app (.var 0) (.app (.var 2) (.var 1))) := by rfl

def openPair : Term 2 :=
  .split (.var 1) (.app (.var 0) (.var 1))
    (.pack (.var 3) (.app (.var 2) (.var 1)) (.var 0))

example : sub swapExpand openPair =
    .split (.var 0) (.app (.var 0) (.app (.var 2) (.var 1)))
      (.pack (.var 2) (.app (.app (.var 3) (.var 2)) (.var 1)) (.var 0)) := by rfl

-- Check the field order independently of both and the general composition law.
example (x y : Term n) : unpack (.app (.var 1) (.var 0)) x y = .app x y := by rfl

example (a x y : Term n) : unpack (wk (wk a)) x y = a := by
  rw [both_wk,inst_wk]

-- A split under a lambda moves outer slots by three.
example : ren (Fin.succ : Ren 2 3)
    (.lam .once (.pass .reuse) (.var 0)
      (.split (.var 0) (.var 2) (.app (.var 3) (.var 0)))) =
    .lam .once (.pass .reuse) (.var 1)
      (.split (.var 0) (.var 3) (.app (.var 4) (.var 0))) := by rfl

example : sub swapExpand (.pi .many (.pass .ghostReuse) (.var 1) (.var 2)) =
    .pi .many (.pass .ghostReuse) (.var 0) (.var 1) := by rfl

end YutaCore.Tests
