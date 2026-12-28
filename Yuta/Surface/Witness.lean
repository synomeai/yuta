import Yuta.Surface.Approval
import Yuta.Kernel.OneContext.Runs

namespace Surface
open UK2 UK3 UK25

/-! ### What an accepted call returns -/

/-- An answer is a normal form that the accepted term reduces to. It has the type
of the call, and it uses no more than the call may. -/
theorem Kernel.answer_safe (d : Kernel) (whole : OneContext.Whole d.module.items) {t ty r}
    (ok : d.accepts t ty = true) (h : d.answer t = .ok r) :
    Star (d.module.scope.at_ (d.entry t)) r ∧ Compute.settled r = true ∧
    _root_.Param.Types d.fams.sig [] r (d.module.scope.at_ (d.entry ty)) ∧
      ∃ u, _root_.Param.Spends (_root_.Param.flat d.fams.sig) [] r u ∧ _root_.Param.Budget (_root_.Param.frame d.fams.sig []) u := by
  simp only [Kernel.accepts,Bool.and_eq_true] at ok
  have good := ok.2
  split at good
  · rename_i q _
    rw [d.module.eq] at q ⊢
    obtain ⟨_,_,u,q⟩ := q
    obtain ⟨p,s⟩ := Machine.answerSound whole h
    obtain ⟨j,_,w,sp,b⟩ := d.module.built.safe d.log.tabled.table.2 q p
    rw [OneContext.wholeCtx whole] at j sp b
    exact ⟨p,s,j,w,sp,b⟩
  · contradiction

#print axioms Kernel.answer_safe
end Surface
