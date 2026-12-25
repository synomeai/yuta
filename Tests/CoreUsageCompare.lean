import Tests.CoreCompare
import K10.Zero.Check
import YutaCore.UsageLaws

/-! Only the comparison target imports the research checker. -/
namespace YutaCore.Compare
open YutaUsage

def count : Q → Yuta.K1.Q
  | .none => .none
  | .once => .once
  | .many => .many

theorem countRank (a : Q) : Yuta.K1.rank (count a) = rank a := by cases a <;> rfl

def grade (d : D) : Yuta.K1.D :=
  ⟨fun i => count (d.get i), by
    intro i j h
    rw [countRank,countRank]
    exact d.ordered i j h⟩

theorem sameBudget (b : Mode) (d : D) :
    decide (Fits b d) = Yuta.K10.Z.accepts (mode b) (grade d) := by
  suffices h : ∀ l r (p : rank r ≤ rank l),
      decide (Fits b (pair l r p)) = Yuta.K10.Z.accepts (mode b) (grade (pair l r p)) by
    simpa only [pairEta] using h _ _ (d.ordered 0 1 (by decide))
  intro l r p
  cases l <;> cases r <;> try contradiction
  all_goals
    cases b with
    | index => rfl
    | pass m => cases m <;> rfl

theorem sameLive (b : Mode) : b.live = Yuta.K10.Z.live (mode b) := by
  cases b with
  | index => rfl
  | pass u => cases u <;> rfl

end YutaCore.Compare
