import Yuta.Kernel.M1.Direct
import Yuta.Kernel.UK3.Normalization
import Yuta.Kernel.UK3.ComputeEnds

namespace M1.Total
open UK2 UK3 UK3.Compute

/-- One traversal of the accessible evaluation graph. No runtime bound. Most
types that a checker meets are normal already, and stay as they are. -/
def nf (t : Expr) (sn : SN t) : Expr := if UK2.normal true t = true then t else Direct.normalize t sn

-- Compatibility in proofs only. No old evaluator is run to construct nf.
theorem computed {t} (sn : SN t) : ∃ n, computeAt n t = .ok (nf t sn) := by
  obtain ⟨n,v,h⟩ := ends sn
  have e : computeAt n t = .ok v := h n (Nat.le_refl _)
  unfold nf
  split
  · rename_i s
    exact ⟨n,by rw [e,← Star.stable (correct e).1 s]⟩
  · exact ⟨n,by rw [Direct.agrees sn e]; exact e⟩

theorem agrees {t u n} (sn : SN t) (e : computeAt n t = .ok u) : nf t sn = u := by
  obtain ⟨_,p⟩ := computed sn
  exact Compute.agrees p e

#print axioms nf
#print axioms agrees
end M1.Total
