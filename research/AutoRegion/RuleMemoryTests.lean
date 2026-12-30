import RuleMemory

namespace AutoRegion.IssuedMemory.Tests
open UK2 UK3 OneContext Research.Ownership

private def linear : Scope := { names := [.pass .reuse,.pass .linear] }
private def layoutAt (i : Nat) : Option Nat := some (13 - i)
private def initial := write (write empty 12 42) 13 23
private def app := Expr.app (.var 1) (.var 0)
private def step (t : Expr) := operation linear t layoutAt initial 5 11
private def cell (m : Option Mem) (i : Nat) := m.map (· i)

#guard cell (step app) 12 == some ⟨1,none⟩
#guard cell (step app) 13 == some ⟨0,some 23⟩
#guard cell (step (.split (.var 1) (.univ 0) (.var 0))) 12 == some ⟨1,none⟩
#guard cell (step (.elim "D" [] (.univ 0) [] (.var 1))) 12 == some ⟨1,none⟩
#guard cell (step (.app (.var 0) (.var 1))) 13 == some ⟨0,some 23⟩
#guard cell (step (.var 1)) 12 == some ⟨0,some 42⟩
#guard cell (operation (view linear (.pass .linear) 0) (.app (.var 0) (.var 1))
  layoutAt initial 5 11) 13 == some ⟨0,some 23⟩
private def box := Expr.intro "D" 0 []
#guard cell (step box) 5 == some ⟨0,some 11⟩
#guard (operation linear box layoutAt initial 12 9).isNone
#guard cell ((step app).bind fun m => operation linear box layoutAt m 12 9) 12 ==
  some ⟨1,some 9⟩

end AutoRegion.IssuedMemory.Tests
