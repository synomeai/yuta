import Yuta.Kernel.OneContext.Consumption

namespace OneContext.ConsumptionTests
open UK2 UK3

private def scope : Scope := { names := [.pass .reuse, .pass .linear] }

#guard scope.consume (.app (.var 1) (.var 0)) == some 1
#guard scope.consume (.split (.var 1) (.univ 0) (.var 0)) == some 1
#guard scope.consume (.elim "D" [] (.univ 0) [] (.var 1)) == some 1
#guard scope.consume (.app (.var 0) (.var 1)) == none
#guard scope.consume (.var 1) == none
#guard scope.consume (.app (.app (.var 1) (.var 0)) (.var 0)) == none
#guard scope.consume (.app (.var 2) (.var 0)) == none

example {D S t a u i} (r : TermOK D S t a u) (hit : S.consume t = some i) :
    S.remaining t u i = 0 ∧ Last u i := by
  exact ⟨by simp [Scope.remaining, hit], (r.consumption hit).1⟩

end OneContext.ConsumptionTests
