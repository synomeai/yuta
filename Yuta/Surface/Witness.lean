import Yuta.Surface.Direct
import Yuta.Surface.Approval

namespace Surface
open Yuta.Term Yuta.Metatheory Yuta.Observation

/-! ### What an accepted call returns -/

private theorem Kernel.reduction_safe (d : Kernel) {t ty r}
    (ok : d.accepts t ty = true) (p : Star (d.module.scope.at_ (d.entry t)) r) :
    _root_.Yuta.Typing.Types d.fams.sig d.module.scope.ctx r (d.module.scope.at_ (d.entry ty)) ∧
      ∃ u, _root_.Yuta.Typing.Spends (_root_.Yuta.Typing.flat d.fams.sig) d.module.scope.ctx r u ∧
        _root_.Yuta.Typing.Budget (_root_.Yuta.Typing.frame d.fams.sig d.module.scope.ctx) u := by
  obtain ⟨_,q⟩ := d.acceptedTerm ok
  rw [d.module.eq] at q p ⊢
  obtain ⟨j,_,budget⟩ := d.module.built.safe d.log.tabled.table.2 q p
  exact ⟨j,budget⟩

/-- Normalizing the scoped term preserves the caller's type and budget even
when unrelated declarations still have no body. -/
theorem Kernel.compute_safe (d : Kernel) {t ty r}
    (ok : d.accepts t ty = true) (h : compute (d.module.scope.at_ (d.entry t)) = .ok r) :
    Star (d.module.scope.at_ (d.entry t)) r ∧ Compute.settled r = true ∧
    _root_.Yuta.Typing.Types d.fams.sig d.module.scope.ctx r (d.module.scope.at_ (d.entry ty)) ∧
      ∃ u, _root_.Yuta.Typing.Spends (_root_.Yuta.Typing.flat d.fams.sig) d.module.scope.ctx r u ∧
        _root_.Yuta.Typing.Budget (_root_.Yuta.Typing.frame d.fams.sig d.module.scope.ctx) u := by
  obtain ⟨p,s⟩ := Compute.correct h
  exact ⟨p,s,d.reduction_safe ok p⟩

/-- An answer is a normal form that the accepted term reduces to. It has the type
of the call, and it uses no more than the call may. -/
theorem Kernel.answer_safe (d : Kernel) (whole : Yuta.Admission.Whole d.module.items) {t ty r}
    (ok : d.accepts t ty = true) (h : d.answer t = .ok r) :
    Star (d.module.scope.at_ (d.entry t)) r ∧ Compute.settled r = true ∧
    _root_.Yuta.Typing.Types d.fams.sig [] r (d.module.scope.at_ (d.entry ty)) ∧
      ∃ u, _root_.Yuta.Typing.Spends (_root_.Yuta.Typing.flat d.fams.sig) [] r u ∧ _root_.Yuta.Typing.Budget (_root_.Yuta.Typing.frame d.fams.sig []) u := by
  have closed : d.module.scope.ctx = [] := by rw [d.module.eq,Yuta.Admission.wholeCtx whole]
  simpa only [closed] using d.compute_safe ok h

/-- Project a semantic value directly. No second evaluation is needed. -/
theorem Kernel.view_of_holds (d : Kernel)
    {t ty v b} (ok : d.accepts t ty = true)
    (holds : Machine.Holds d.fams true v (d.module.scope.at_ (d.entry t)))
    (shown : Machine.view d.families v = .ok b) :
    ∃ w, payload d.families limit w = .ok b ∧
      ∀ n r, computeAt n (d.module.scope.at_ (d.entry t)) = .ok r → r = w := by
  obtain ⟨_,j⟩ := d.acceptedTerm ok
  obtain ⟨w,_,_,project,unique,_⟩ :=
    holds.normal (_root_.Yuta.Typing.rawSN d.log.tabled.table.2.ready d.module.known.formed j.typed)
  exact ⟨w,(project limit b).mp shown,unique⟩

/-- The same observation for the short-circuiting evaluator used by run. -/
theorem Kernel.shortView_safe (d : Kernel) (whole : Yuta.Admission.Whole d.module.items)
    {t ty v b} {c : Kernel.Call d t} (hit : d.compileCall t ty = some c)
    (loaded : d.executeCall whole c = .ok v) (shown : Machine.view d.families v = .ok b) :
    ∃ w, payload d.families limit w = .ok b ∧
      ∀ n r, computeAt n (d.module.scope.at_ (d.entry t)) = .ok r → r = w := by
  have ok := (d.compileCall_iff t ty).mp (by rw [hit]; rfl)
  exact d.view_of_holds ok ((d.execute whole c).answer loaded) shown

private theorem Kernel.Call.sn {d : Kernel} {t} (c : d.Call t) :
    SN (d.module.scope.at_ (d.entry t)) := by
  rw [← c.eq]
  exact _root_.Yuta.Typing.rawSN d.log.tabled.table.2.ready d.module.known.formed c.issued.typed

/-- To compare two successful executions it suffices to join their scoped
source terms. Neither the instructions nor the execution depths have to agree. -/
theorem Kernel.sameView (d : Kernel) (whole : Yuta.Admission.Whole d.module.items)
    {t r n m v u} {c : d.Call t} {k : d.Call r}
    (eq : Join (d.module.scope.at_ (d.entry t)) (d.module.scope.at_ (d.entry r)))
    (a : d.executeAt whole c n = .ok v) (b : d.executeAt whole k m = .ok u)
    (l : Nat) (w : View) :
    Machine.viewAt d.families l v = .ok w ↔ Machine.viewAt d.families l u = .ok w :=
  ((d.execute whole c).answer a).sameView ((d.execute whole k).answer b) c.sn eq l w

/-- A checked closed call and the kernel normalizer converge on the same
observable data. Depths used to inspect the answer are independent of the
depth needed to evaluate it. No second evaluation is performed by run. -/
theorem Kernel.commonResult (d : Kernel) (whole : Yuta.Admission.Whole d.module.items)
    {t : Expr} (c : d.Call t) :
    let x := d.module.scope.at_ (d.entry t)
    ∃ v w, Machine.Holds d.fams true v x ∧ Star x w ∧ Compute.settled w = true ∧
      (∀ l b, Machine.viewAt d.families l v = .ok b ↔ payload d.families l w = .ok b) ∧
      ∃ n, ∀ m ≥ n, d.executeAt whole c m = .ok v ∧ computeAt m x = .ok w := by
  obtain ⟨x,eq,q,_,rfl⟩ := c
  subst x
  obtain ⟨v,w,h,p,s,view,_,_,_,both⟩ :=
    Machine.Direct.projections d.log.tabled.table.2 d.module whole q
  exact ⟨v,w,h,p,s,view,both⟩

/-- A successful CLI observation, in any context, is the visible part of
a normal form of the accepted term with its declared type and budget. -/
theorem Kernel.runView_safe (d : Kernel) {t ty refused b}
    (hit : d.runView t ty refused = .ok b) :
    d.accepts t ty = true ∧ ∃ r,
      Star (d.module.scope.at_ (d.entry t)) r ∧ Compute.settled r = true ∧
      payload d.families limit r = .ok b ∧
      _root_.Yuta.Typing.Types d.fams.sig d.module.scope.ctx r (d.module.scope.at_ (d.entry ty)) ∧
      ∃ u, _root_.Yuta.Typing.Spends (_root_.Yuta.Typing.flat d.fams.sig) d.module.scope.ctx r u ∧
        _root_.Yuta.Typing.Budget (_root_.Yuta.Typing.frame d.fams.sig d.module.scope.ctx) u := by
  unfold runView at hit
  split at hit
  · rename_i closed
    have whole := d.isClosed_iff.mp closed
    split at hit
    · contradiction
    rename_i c compiled
    rw [d.direct_view] at hit
    obtain ⟨v,ran,shown⟩ := bindOK.mp hit
    have ok := (d.compileCall_iff t ty).mp (by rw [compiled]; rfl)
    obtain ⟨r,p,s,project,_⟩ := ((d.execute whole c).answer ran).normal c.sn
    exact ⟨ok,r,p,s,(project limit b).mp shown,d.reduction_safe ok p⟩
  · split at hit
    · contradiction
    rename_i x checked
    obtain ⟨ok,rfl⟩ := (d.checkedScope_iff t ty).mp checked
    obtain ⟨r,normal,shown⟩ := bindOK.mp hit
    obtain ⟨p,s,safe⟩ := d.compute_safe ok normal
    refine ⟨ok,r,p,s,?_,safe⟩
    cases e : payload d.families limit r <;> simp [e,Except.mapError] at shown ⊢
    exact shown

#print axioms Kernel.sameView
#print axioms Kernel.commonResult
#print axioms Kernel.runView_safe
#print axioms Kernel.shortView_safe
#print axioms Kernel.compute_safe
#print axioms Kernel.view_of_holds
#print axioms Kernel.answer_safe
end Surface
