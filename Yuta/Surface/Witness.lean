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

/-- The observation belongs to a typed, in-budget normal form of this call. -/
def Kernel.NormalView (d : Kernel) (t ty : Expr) (b : View) : Prop :=
    d.accepts t ty = true ∧ ∃ r,
      Star (d.module.scope.at_ (d.entry t)) r ∧ Compute.settled r = true ∧
      payload d.families limit r = .ok b ∧
      _root_.Yuta.Typing.Types d.fams.sig d.module.scope.ctx r (d.module.scope.at_ (d.entry ty)) ∧
      ∃ u, _root_.Yuta.Typing.Spends (_root_.Yuta.Typing.flat d.fams.sig) d.module.scope.ctx r u ∧
        _root_.Yuta.Typing.Budget (_root_.Yuta.Typing.frame d.fams.sig d.module.scope.ctx) u

/-- The evaluator only needs to justify the visible data. Acceptance, type
and budget follow from the checked call for every implementation. -/
theorem Kernel.runViewUsing_safe (d : Kernel)
    (observe : ∀ {t}, d.Call t → Yuta.Admission.Whole d.module.items → E View)
    (sound : ∀ {t} (c : d.Call t) whole b, observe c whole = .ok b →
      ∃ r, Star (d.module.scope.at_ (d.entry t)) r ∧ Compute.settled r = true ∧
        payload d.families limit r = .ok b)
    {t ty refused b} (hit : d.runViewUsing observe t ty refused = .ok b) :
    d.NormalView t ty b := by
  unfold runViewUsing at hit
  split at hit
  · rename_i closed
    have whole := d.isClosed_iff.mp closed
    split at hit
    · contradiction
    rename_i c compiled
    have ok := (d.compileCall_iff t ty).mp (by rw [compiled]; rfl)
    obtain ⟨r,p,s,shown⟩ := sound c whole b hit
    exact ⟨ok,r,p,s,shown,d.reduction_safe ok p⟩
  · split at hit
    · contradiction
    rename_i x checked
    obtain ⟨ok,rfl⟩ := (d.checkedScope_iff t ty).mp checked
    obtain ⟨r,normal,shown⟩ := bindOK.mp hit
    obtain ⟨p,s,safe⟩ := d.compute_safe ok normal
    refine ⟨ok,r,p,s,?_,safe⟩
    cases e : payload d.families limit r <;> simp [e,Except.mapError] at shown ⊢
    exact shown

/-- A successful CLI observation, in any context, is the visible part of
a normal form of the accepted term with its declared type and budget. -/
theorem Kernel.runView_safe (d : Kernel) {t ty refused b}
    (hit : d.runView t ty refused = .ok b) :
    d.NormalView t ty b := by
  refine d.runViewUsing_safe
    (fun c whole => AutoRegion.Joint.Closure.IssuedRun.observeOwned c whole limit) ?_ hit
  intro t c whole b h
  obtain ⟨_,_,_,_,_,_,w,_,_,_,_,path,normal,_,shown⟩ :=
    AutoRegion.Joint.Closure.IssuedRun.observeOwned_safe c whole h
  exact ⟨w,path,normal,shown⟩

/-- The actual argument checker fixes the world, scope, call and dependent
result type. The same view must come from that call and produce this exact
text. Hidden fields can print as underscores, so this asserts no round trip. -/
def World.RunResultFor {α : Type} (w : World) (key : String) (inputs : List α)
    (read : α → Err Syn) (text : String)
    (observe : Kernel → Expr → Expr → (Unit → String) → E View) : Prop :=
  ∃ world scope call ty view result,
    w.prepareRun key inputs read = .ok (world, scope, call, ty) ∧
    (∃ refused, observe world.env.kernel call ty refused = .ok view) ∧
    world.env.kernel.NormalView call ty view ∧
    world.readView ty view = some result ∧
    {world with readers := some scope, shapes := []}.print [] result = text

abbrev World.RunResult {α : Type} (w : World) (key : String) (inputs : List α)
    (read : α → Err Syn) (text : String) :=
  w.RunResultFor key inputs read text Kernel.runView

theorem World.runUsing_safe {α : Type} (w : World) {key inputs text} {read : α → Err Syn}
    (observe : Kernel → Expr → Expr → (Unit → String) → E View)
    (sound : ∀ d t ty refused b, observe d t ty refused = .ok b → d.NormalView t ty b)
    (hit : w.runUsing observe key inputs read = .ok text) :
    w.RunResultFor key inputs read text observe := by
  unfold runUsing at hit
  obtain ⟨⟨world,scope,call,ty⟩,prepared,rest⟩ := bindOK.mp hit
  obtain ⟨view,seen,printed⟩ := bindOK.mp rest
  cases h : world.readView ty view with
  | none => simp [h] at printed
  | some result =>
    simp only [h] at printed
    exact ⟨world,scope,call,ty,view,result,prepared,⟨_,seen⟩,
      sound _ _ _ _ _ seen,h,Except.ok.inj printed⟩

theorem World.runWith_safe {α : Type} (w : World) {key inputs text} {read : α → Err Syn}
    (hit : w.runWith key inputs read = .ok text) :
    w.RunResult key inputs read text :=
  w.runUsing_safe Kernel.runView (fun d _ _ _ _ => d.runView_safe) hit

theorem World.run_safe (w : World) {key inputs text}
    (hit : w.run key inputs = .ok text) :
    w.RunResult key inputs parseTerm text :=
  w.runWith_safe hit

theorem CheckedWorld.run_safe {prepare : Builder} {all : List Spec}
    (c : CheckedWorld prepare all) {key inputs text}
    (hit : c.run key inputs = .ok text) :
    c.world.RunResult key inputs parseTerm text :=
  c.world.run_safe hit

/-- The CLI checks names before calling this entry point with parsed syntax. -/
theorem CheckedWorld.runParsed_safe {prepare : Builder} {all : List Spec}
    (c : CheckedWorld prepare all) {key inputs text}
    (hit : c.runParsed key inputs = .ok text) :
    c.world.RunResult key inputs .ok text :=
  c.world.runWith_safe hit

#print axioms World.run_safe
#print axioms CheckedWorld.runParsed_safe
#print axioms Kernel.sameView
#print axioms Kernel.commonResult
#print axioms Kernel.runView_safe
#print axioms Kernel.shortView_safe
#print axioms Kernel.compute_safe
#print axioms Kernel.view_of_holds
#print axioms Kernel.answer_safe
end Surface
