import research.UK3.Normalization
import research.UK3.ComputeEnds

namespace M1.Total
open UK2 UK3 UK3.Compute

/-- Try larger bounds until one is enough. The first is `UK2.limit`, so in
practice this is one call of `UK2.compute`. -/
def seek (r : Nat → E α) (h : Ends r) (n : Nat) : {v // ∃ m, r m = .ok v} :=
  match e : r n with
  | .ok v => ⟨v,n,e⟩
  | .error _ => seek r h (2*n+1)
termination_by h.choose - n
decreasing_by
  obtain ⟨_,all⟩ := h.choose_spec
  have : ¬ h.choose ≤ n := fun le => by simp [all n le] at e
  omega

def nfFrom (n : Nat) (t : Expr) (sn : SN t) : Expr := (seek (computeAt · t) (ends sn) n).val
theorem computedFrom (n : Nat) {t} (sn : SN t) : ∃ m, computeAt m t = .ok (nfFrom n t sn) :=
  (seek (computeAt · t) (ends sn) n).property

/-- The normal form of a term that is known to terminate. The bound that is
enough occurs only in the proof. -/
def nf (t : Expr) (sn : SN t) : Expr := nfFrom limit t sn
theorem computed {t} (sn : SN t) : ∃ n, computeAt n t = .ok (nf t sn) := computedFrom limit sn

theorem agrees {t u n} (sn : SN t) (e : norm n t = .ok u) : nf t sn = u := by
  obtain ⟨_,p⟩ := computed sn
  exact Compute.agrees p e

#print axioms nf
#print axioms agrees
end M1.Total
