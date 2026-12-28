import Yuta.Surface.Approval
import Yuta.Kernel.OneContext.Runs

namespace Surface
open UK2 UK3 UK25

/-! ### What an accepted call returns -/

private theorem Kernel.reduction_safe (d : Kernel) {t ty r}
    (ok : d.accepts t ty = true) (p : Star (d.module.scope.at_ (d.entry t)) r) :
    _root_.Param.Types d.fams.sig d.module.scope.ctx r (d.module.scope.at_ (d.entry ty)) ∧
      ∃ u, _root_.Param.Spends (_root_.Param.flat d.fams.sig) d.module.scope.ctx r u ∧
        _root_.Param.Budget (_root_.Param.frame d.fams.sig d.module.scope.ctx) u := by
  simp only [Kernel.accepts,Bool.and_eq_true] at ok
  have good := ok.2
  split at good
  · rename_i q _
    rw [d.module.eq] at q p ⊢
    obtain ⟨_,_,u,q⟩ := q
    obtain ⟨j,_,budget⟩ := d.module.built.safe d.log.tabled.table.2 q p
    exact ⟨j,budget⟩
  · contradiction

/-- Normalizing the scoped term preserves the caller's type and budget even
when unrelated declarations still have no body. -/
theorem Kernel.compute_safe (d : Kernel) {t ty r}
    (ok : d.accepts t ty = true) (h : compute (d.module.scope.at_ (d.entry t)) = .ok r) :
    Star (d.module.scope.at_ (d.entry t)) r ∧ Compute.settled r = true ∧
    _root_.Param.Types d.fams.sig d.module.scope.ctx r (d.module.scope.at_ (d.entry ty)) ∧
      ∃ u, _root_.Param.Spends (_root_.Param.flat d.fams.sig) d.module.scope.ctx r u ∧
        _root_.Param.Budget (_root_.Param.frame d.fams.sig d.module.scope.ctx) u := by
  obtain ⟨p,s⟩ := Compute.correct h
  exact ⟨p,s,d.reduction_safe ok p⟩

/-- An answer is a normal form that the accepted term reduces to. It has the type
of the call, and it uses no more than the call may. -/
theorem Kernel.answer_safe (d : Kernel) (whole : OneContext.Whole d.module.items) {t ty r}
    (ok : d.accepts t ty = true) (h : d.answer t = .ok r) :
    Star (d.module.scope.at_ (d.entry t)) r ∧ Compute.settled r = true ∧
    _root_.Param.Types d.fams.sig [] r (d.module.scope.at_ (d.entry ty)) ∧
      ∃ u, _root_.Param.Spends (_root_.Param.flat d.fams.sig) [] r u ∧ _root_.Param.Budget (_root_.Param.frame d.fams.sig []) u := by
  obtain ⟨p,s⟩ := Machine.answerSound whole h
  rw [← d.module.eq] at p
  have safe := d.reduction_safe ok p
  rw [d.module.eq,OneContext.wholeCtx whole] at safe
  rw [d.module.eq] at p ⊢
  exact ⟨p,s,safe⟩

/-- The view used by World.run is the projection of the kernel normal form.
The actual machine bound suffices whenever loading succeeds. No second
evaluation or assumption of success at the kernel's fixed bound is needed. -/
theorem Kernel.view_safe (d : Kernel) (whole : d.module.items.all (·.body.isSome) = true)
    {t ty v b} (ok : d.accepts t ty = true) (loaded : d.load t = .ok v)
    (shown : Machine.view d.families v = .ok b) :
    ∃ w, payload d.families limit w = .ok b ∧
      ∀ n r, Machine.answerAt n d.module.items (d.entry t) = .ok r → r = w := by
  obtain ⟨v',w,⟨n,ev⟩,unique,view⟩ := d.runs (List.all_eq_true.mp whole) ok
  have eq := Machine.Agree.load (d := d.families) limit n d.module.items (d.entry t)
    v v' loaded (ev n (Nat.le_refl _))
  cases eq
  exact ⟨w,(view limit b).mp shown,unique⟩

#print axioms Kernel.compute_safe
#print axioms Kernel.view_safe
#print axioms Kernel.answer_safe
end Surface
