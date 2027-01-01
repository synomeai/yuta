import Yuta.Kernel_CompositionOrigin_Phase

namespace CompositionOrigin.Phase.Tests
open Compatibility
open scoped Yuta.Minimality.Facts

-- The original policy laws and counterexamples survive the embedding.
example (n : Nat) :
    let P := Limits.exact
    let x := P.obs [()]
    principalFact P (P.copies x n) ≤ principalFact P x ↔ n = 1 :=
  (permits _ _ n).symm.trans (Limits.linear n)

example :
    let P := Limits.gap
    let r := P.obs [(),()]
    let A := principalFact P r
    tensor P A A ≤ A ∧ ¬ one P ≤ A := by
  intro P r A
  obtain ⟨_,copy,drop⟩ := Limits.copyWithoutDrop
  change P.permits r 2 at copy
  change ¬ P.permits r 0 at drop
  rw [permits,Policy.copies,Policy.copies,Policy.copies,P.unit,← principal_tensor] at copy
  rw [permits,Policy.copies,principal_zero] at drop
  exact ⟨copy,drop⟩

-- Unrestricted weakening and contraction both fail on closed predicates.
example :
    let P := Limits.exact
    let r := P.obs [()]
    ¬ principalFact P r ≤ one P := by
  intro P r h
  rw [← principal_zero,principal_le] at h
  have bad := h r (by change 1 = (1 : Nat); rfl)
  exact (by decide : (2 : Nat) ≠ 1) bad

example :
    let P := Limits.gap
    let r := P.obs [()]
    ¬ principalFact P r ≤ tensor P (principalFact P r) (principalFact P r) := by
  intro P r h
  rw [principal_tensor,principal_le] at h
  exact h P.zero (by change (2 : Nat) ≠ 1; decide) rfl

-- The closed unit itself is reusable, even when the empty list fails.
example {X : Type} (P : Policy X) : bang P (one P) = one P := by
  rw [← bang_top, digging]

#print axioms nucleus
#print axioms assoc
#print axioms sup_tensor
#print axioms residuation
#print axioms linear_implication
#print axioms cut
#print axioms seely
#print axioms whyNot_rules
#print axioms density
#print axioms permits
end CompositionOrigin.Phase.Tests
