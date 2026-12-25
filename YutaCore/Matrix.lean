import YutaCore.UsageLaws
import YutaUsage.Matrix

/-! Usage matrices with A1.3 budgets on actual contexts. -/
namespace YutaCore
open YutaUsage
variable {n : Nat}

variable {k m p : Nat} {g : Ctx n} {h : Ctx m} {d : Ctx p} {M : Mat D m n}

def Upper (g : Ctx n) (h : Ctx m) (M : Mat D m n) :=
  Below (act M (Mode.weight ∘ modes g)) (Mode.weight ∘ modes h)

def Safe (g : Ctx n) (h : Ctx m) (M : Mat D m n) :=
  ∀ v, Budget g v → Budget h (act M v)

theorem endpoints : Safe g h M ↔
    Below (Mode.low ∘ modes h) (act M (Mode.low ∘ modes g)) ∧ Upper g h M := by
  constructor
  · intro s
    exact ⟨fun i c => (s _ (fun _ j => ⟨Nat.le_refl _,bounds _ j⟩) i c).1,
           fun i c => (s _ (fun _ j => ⟨bounds _ j,Nat.le_refl _⟩) i c).2⟩
  · rintro ⟨l,u⟩ v ok i c
    exact ⟨(l.trans (monotone M (fun j k => (ok j k).1))) i c,
      ((monotone M (fun j k => (ok j k).2)).trans u) i c⟩

theorem Safe.comp {N : Mat D p m} (s : Safe g h M) (t : Safe h d N) :
    Safe g d (mul N M) := by
  intro v ok
  rw [← compose]
  exact t _ (s _ ok)

theorem Upper.up (u : Upper g h M) (k : Mode) (a : Term n) (b : Term m) :
    Upper (.bind g k a) (.bind h k b) (lift M) := by
  intro i c
  cases i using Fin.cases with
  | zero => rw [headAct]; exact Nat.le_refl _
  | succ i => rw [tailAct]; exact u i c

def CanCapture (g : Ctx n) (d : Demand n) :=
  ∀ i, (modes g i).weight.get 0 = .many ∨ (d i).get 0 = 0

private theorem scalar (x y : Q) :
    (y = .many ∨ x = 0) ↔ rank (Q.many*x) ≤ rank y := by
  cases x <;> cases y <;> decide

theorem capture_iff {v : Demand n} : CanCapture g v ↔
    Below (fun i => Mode.weight (.pass .ghostReuse) * v i) (Mode.weight ∘ modes g) := by
  constructor
  · intro h i c
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
    · exact (scalar _ _).mp (h i)
    · exact Nat.zero_le _
  · exact fun h i => (scalar _ _).mpr (h i 0)

theorem capture_preserved {d : Demand n}
    (upper : Below (act M (Mode.weight ∘ modes g)) (Mode.weight ∘ modes h)) (cap : CanCapture g d) :
    CanCapture h (act M d) := by
  have h := (monotone M (capture_iff.mp cap)).trans upper
  rw [act_scale] at h
  exact capture_iff.mpr h

end YutaCore
