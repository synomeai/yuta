import research.B51.Check
import research.GradeContracts

namespace B51
open YutaUsage (D Fits)
open GradeContracts (casesD)
-- Index arguments have demand zero. The step itself is invoked once
-- here and remains available to all recursive calls.
theorem unaryCost (z s l : D) :
    charge .unary z s l = s + (0 * l + charge .unary z s l) := by
  apply YutaUsage.Grade.ext; intro i
  change l.get i + (1 * z.get i) + (many.weight.get i * s.get i) =
    s.get i + (0 * l.get i + (l.get i + 1 * z.get i + many.weight.get i * s.get i))
  rw [show many.weight.get i = .many by rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl]
  cases l.get i <;> cases z.get i <;> cases s.get i <;> rfl

theorem binaryCost (z s a l r : D) :
    charge .binary z s (a + l + r) =
      s + a + 0*l + 0*r + charge .binary z s l + charge .binary z s r := by
  apply YutaUsage.Grade.ext; intro i
  change a.get i + l.get i + r.get i + many.weight.get i * z.get i + many.weight.get i * s.get i =
    s.get i + a.get i + 0 * l.get i + 0 * r.get i +
    (l.get i + many.weight.get i * z.get i + many.weight.get i * s.get i) +
    (r.get i + many.weight.get i * z.get i + many.weight.get i * s.get i)
  rw [show many.weight.get i = .many by rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl]
  cases a.get i <;> cases l.get i <;> cases r.get i <;> cases z.get i <;> cases s.get i <;> rfl

-- The base contracts to z alone. Exact mandatory use is retained under
-- the capture check; the same numeric estimate need not be retained.
theorem baseBudget (k : Shape) (b : YutaUsage.Mode) (z s : D)
    (cs : (b.weight.get 0) = .many ∨ s.get 0 = 0)
    (cz : k = .binary → b.weight.get 0 = .many ∨ z.get 0 = 0)
    (ok : Fits b (charge k z s 0)) : Fits b z := by
  rcases casesD z with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases casesD s with rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases k <;> cases b with
    | index => revert cs cz ok; decide
    | pass p => cases p <;> revert cs cz ok <;> decide
end B51

namespace B51
open YutaUsage (D)
theorem chainCost (z s a l : D) :
    charge .chain z s (a + l) = s + a + 0*l + charge .chain z s l := by
  apply YutaUsage.Grade.ext; intro i
  change a.get i + l.get i + 1 * z.get i + many.weight.get i * s.get i =
    s.get i + a.get i + 0 * l.get i +
    (l.get i + 1 * z.get i + many.weight.get i * s.get i)
  rw [show many.weight.get i = .many by rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl]
  cases a.get i <;> cases l.get i <;> cases s.get i <;> cases z.get i <;> rfl
end B51
