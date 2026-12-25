import research.M1.Direct
import research.UK3.Normalization
import research.UK3.ComputeEnds

namespace M1.Total
open UK2 UK3 UK3.Compute

/-- One traversal of the accessible evaluation graph. No runtime bound. -/
def nf (t : Expr) (sn : SN t) : Expr := Direct.normalize t sn

-- Compatibility in proofs only. No old evaluator is run to construct nf.
theorem computed {t} (sn : SN t) : ∃ n, computeAt n t = .ok (nf t sn) := by
  obtain ⟨n,v,h⟩ := ends sn
  have e := h n (Nat.le_refl _)
  exact ⟨n,by rw [nf,Direct.agrees sn e]; exact e⟩

theorem agrees {t u n} (sn : SN t) (e : computeAt n t = .ok u) : nf t sn = u := by
  obtain ⟨_,p⟩ := computed sn
  exact Compute.agrees p e

#print axioms nf
#print axioms agrees
end M1.Total
