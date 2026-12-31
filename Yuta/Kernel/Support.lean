import Yuta.Kernel.SubstitutionAction

namespace Yuta.Metatheory
open Yuta.Term

/-- The free variables of a term, as the bits of a number. -/
def footprint : Expr → Nat
  | .var i => 1 <<< i
  | .univ _ | .global _ => 0
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t => footprint a ||| footprint t >>> 1
  | .app f x => footprint f ||| footprint x
  | .pack a x y => footprint a ||| footprint x ||| footprint y
  | .split x m b => footprint x ||| footprint m >>> 1 ||| footprint b >>> 2
  | .fam _ xs | .intro _ _ xs => all xs
  | .elim _ _ m bs x => footprint m ||| all bs ||| footprint x
where all : List Expr → Nat
  | [] => 0
  | x::xs => footprint x ||| all xs

/-- A premise is available at each requested index. -/
def On (P : Nat → Prop) (m : Nat) := ∀ i, m.testBit i = true → P i

namespace On
variable {P Q : Nat → Prop} {m n i : Nat}

theorem ofAll (h : ∀ i, P i) : On P m := fun i _ => h i

theorem var : On P (1 <<< i) ↔ P i := by
  simp [On,Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem zero : On P 0 := by simp [On]

theorem union : On P (m ||| n) ↔ On P m ∧ On P n := by
  simp only [On,Nat.testBit_or,Bool.or_eq_true]
  exact ⟨fun h => ⟨fun j b => h j (.inl b), fun j b => h j (.inr b)⟩,
    fun h j b => b.elim (h.1 j) (h.2 j)⟩

theorem shift (h : On P (m >>> 1)) (step : Q 0 ∧ ∀ i, P i → Q (i+1)) : On Q m := by
  intro i bit
  cases i with
  | zero => exact step.1
  | succ i => exact step.2 i (h i (by simpa [Nat.testBit_shiftRight,Nat.add_comm] using bit))

theorem mem {xs : List Expr} {x} (h : On P (footprint.all xs)) (hx : x ∈ xs) :
    On P (footprint x) := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [footprint.all,union] at h
    rcases List.mem_cons.mp hx with rfl | t
    · exact h.1
    · exact ih h.2 t
end On
end Yuta.Metatheory
