import research.RequiredInputs
import research.PolicyBoundary
import research.AdmissionPreservation

namespace Yuta.Decision.Requirements
variable {I X : Type}

/-- Propositional observations use logical equivalence in place of equality. -/
theorem support_iff (all : List I) (cover : ∀ i, i ∈ all)
    (p : (I → X) → Prop) (s : I → Prop) :
    (∀ x y, (∀ i, s i → x i = y i) → (p x ↔ p y)) ↔
    ∀ i, (∃ x y, (∀ j, j ≠ i → x j = y j) ∧ ¬ (p x ↔ p y)) → s i := by
  simpa only [Dependence.Enough, Dependence.Needed, id_eq, ne_eq, eq_iff_iff]
    using Dependence.exactSupport s all cover p

-- If only diagonal pairs are legal, either coordinate suffices, but
-- the intersection of these sufficient coordinate sets does not.
def diagonal (f : Bool → Bool) := f true = f false
def onDomain (s : Bool → Prop) :=
  ∀ x y, diagonal x → diagonal y → (∀ i, s i → x i = y i) → x true = y true

theorem noLeast :
    onDomain (fun i => i = true) ∧ onDomain (fun i => i = false) ∧
    ¬ onDomain (fun i => i = true ∧ i = false) := by
  refine ⟨fun _ _ _ _ h => h true rfl,fun _ _ a b h => a.trans ((h false rfl).trans b.symm),?_⟩
  intro h
  exact Bool.false_ne_true (h (fun _ => false) (fun _ => true) rfl rfl
    (fun _ e => (Bool.false_ne_true (e.2.symm.trans e.1)).elim))

#print axioms support_iff
#print axioms noLeast
end Yuta.Decision.Requirements
