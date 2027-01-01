import Yuta.Kernel_FiniteContract
import Yuta.Kernel_JointRows
import Yuta.Kernel_ResidualBudget

namespace Yuta.Decision.BudgetAlgebra
open Yuta.Decision.Requirements
variable {D : Type}

def rest (op : D → D → D) (p : D → Prop) (x : D) := fun y => p (op x y)

theorem staging (op : D → D → D) :
    (∀ p x y, rest op (rest op p x) y = rest op p (op x y)) ↔
    ∀ x y z, op x (op y z) = op (op x y) z := by
  constructor
  · intro h x y z
    exact (congrFun (h (fun v => op x (op y z) = v) x y) z).mp rfl
  · intro h p x y
    funext z; simp only [rest,h]

-- Unit laws suffice. No order, commutativity or finite carrier required.
theorem independent (op : D → D → D) (e : D)
    (left : ∀ x, op e x = x) (right : ∀ x, op x e = x) (p : D → Prop) :
    Independent (rest op p) ↔ ∀ x y, p (op x y) ↔ p x ∧ p y := by
  constructor
  · intro h x y
    have cross := (independent_iff _).mp h
    constructor
    · intro t
      have z := cross e (op x y) (op x y) e (by unfold rest; rw [left]; exact t)
        (by unfold rest; rw [right]; exact t)
      have a := cross x e y e t z
      have b := cross e x e y z t
      unfold rest at a b; rw [right] at a; rw [left] at b; exact ⟨a,b⟩
    · rintro ⟨a,b⟩
      exact cross x e e y (by unfold rest; rw [right]; exact a)
        (by unfold rest; rw [left]; exact b)
  · exact fun h => ⟨p,p,h⟩

-- Natural usage, interval [lo,hi] with lo ≤ hi. Includes affine [0,1].
def interval (lo hi n : Nat) := lo ≤ n ∧ n ≤ hi

theorem finiteCap (lo hi : Nat) (valid : lo ≤ hi) :
    Independent (rest (· + ·) (interval lo hi)) ↔ hi = 0 := by
  rw [independent _ 0 Nat.zero_add Nat.add_zero]
  unfold interval
  constructor
  · intro h
    have t := (h hi hi).mpr ⟨⟨valid,Nat.le_refl _⟩,valid,Nat.le_refl _⟩
    omega
  · intro eq x y; omega

theorem affine :
    ¬ Independent (rest (· + ·) (interval 0 1)) :=
  fun h => Nat.one_ne_zero ((finiteCap 0 1 (by decide)).mp h)

theorem unboundedReusable :
    Independent (rest (fun x y : Nat => x+y) (fun _ => True)) :=
  ⟨fun _ => True,fun _ => True,by simp [rest]⟩

theorem repeatFinite (lo hi x r : Nat) :
    (∀ n : Nat, interval lo hi (n*x+r)) ↔ x = 0 ∧ interval lo hi r := by
  constructor
  · intro h
    have z := h (hi+1)
    unfold interval at z
    refine ⟨?_,by simpa using h 0⟩
    apply Classical.byContradiction; intro ne
    have t := Nat.mul_le_mul_left (hi+1) (show 1 ≤ x by omega)
    rw [Nat.mul_one] at t; omega
  · rintro ⟨rfl,k⟩ n; simpa using k

theorem twiceInsufficient :
    interval 0 2 1 ∧ interval 0 2 (1+1) ∧ ¬ ∀ n : Nat, interval 0 2 (n*1+0) :=
  ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,
    fun h => Nat.one_ne_zero ((repeatFinite ..).mp h).1⟩

-- A fixed finite cap admits exact residuals. An unbounded family of
-- exact targets cannot be represented by a uniform finite test suite.
theorem natResidual (lo hi x y : Nat) :
    interval lo hi (x+y) ↔ x ≤ hi ∧ interval (lo-x) (hi-x) y := by
  unfold interval; omega

theorem exactTargets :
    ¬ FiniteTests (fun hi y : Nat => interval hi hi y) := by
  have e : (fun hi y : Nat => interval hi hi y) = (fun hi y : Nat => hi = y) := by
    funext hi y; apply propext; unfold interval; omega
  rw [e]; exact unbounded

#print axioms staging
#print axioms independent
#print axioms finiteCap
#print axioms repeatFinite
#print axioms exactTargets
end Yuta.Decision.BudgetAlgebra

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory YutaUsage Yuta.Decision.Requirements

theorem residualCriterion (m : Grant) :
    Independent (fun x y : D => Fits m (x+y)) ↔
      ∀ x z, (∃ y, Fits m (x+y)) → (∃ y, Fits m (z+y)) →
        remaining m x = remaining m z := by
  rw [sameRemainders]
  simp only [contract_exact,funext_iff,eq_iff_iff]

-- Zero demand is feasible exactly when each finite channel has weight zero.
theorem independentMode (m : Grant) :
    Independent (fun x y : D => Fits m (x+y)) ↔ m.low = 0 := by
  refine (BudgetAlgebra.independent (· + ·) 0 Rig.za Rig.az (Fits m)).trans ?_
  have free : Fits m 0 ↔ m.low = 0 := by
    constructor
    · intro h
      exact Grade.ext fun i => rank_injective (Nat.le_antisymm (h i).1 (Nat.zero_le _))
    · intro h i
      rw [h]; exact ⟨Nat.le_refl _,Nat.zero_le _⟩
  constructor
  · intro split
    have pay : Fits m m.low := fun i => ⟨Nat.le_refl _,bounds m i⟩
    exact free.mp ((split 0 m.low).mp (by rwa [Rig.za])).1
  · intro lo x y
    have channel (a b w : Q) : Usage.Small 0 w → (Usage.Small (a+b) w ↔ Usage.Small a w ∧ Usage.Small b w) := by
      cases w <;> cases a <;> cases b <;> decide
    rw [Usage.fits_iff,Usage.fits_iff,Usage.fits_iff,← forall_and]
    exact forall_congr' fun i => channel _ _ _ (Usage.fits_iff.mp (free.mpr lo) i)

#print axioms independentMode
#print axioms residualCriterion
end Yuta.Decision.Total
