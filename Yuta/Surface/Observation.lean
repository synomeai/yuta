import Yuta.Surface.Witness

/-! Equality of the two observable results is evidence carried by a successful
execution. It includes the family, tag and the order of every visible child. -/
namespace Surface
open Yuta.Term Yuta.Observation

namespace Machine
open Yuta.Admission Yuta.Metatheory
variable {D : Fams}

/-- Diagnostics need no written result type. Use the same issued derivation
for a reference value or a directly observable result. -/
@[inline] def withIssued {α : Type} (ready : Yuta.Typing.Ready D.sig)
    (m : Yuta.Admission.Module D) (t : Expr)
    (use : Whole m.items → Issued D m.scope t → E α) : E α :=
  if whole : m.items.all (·.body.isSome) then
    match Direct.issue ready m.known t with
    | .error e => .error e
    | .ok r => use (List.all_eq_true.mp whole) r
  else .error "open module"

def loadAt (ready : Yuta.Typing.Ready D.sig) (n : Nat) (m : Yuta.Admission.Module D) (t : Expr) : E Value :=
  withIssued ready m t fun whole r => Direct.run ready m whole n r

def observeAt (ready : Yuta.Typing.Ready D.sig) (m : Yuta.Admission.Module D) (t : Expr)
    (d : Yuta.Term.Env) (n l : Nat) : E View :=
  withIssued ready m t fun _ r =>
    Native.execute m (Direct.demand r.cost) (r.output.emit (m.scope.names.map (·.live))) n >>=
      Machine.viewAt d l

theorem observeAt_eq (ready : Yuta.Typing.Ready D.sig) (m : Yuta.Admission.Module D) (t : Expr)
    (d : Yuta.Term.Env) (n l : Nat) :
    observeAt ready m t d n l = (loadAt ready n m t >>= Machine.viewAt d l) := by
  unfold observeAt loadAt withIssued
  split
  · split
    · rfl
    · exact Native.view_execute m _ _ d n l
  · rfl

theorem loadHolds (T : Yuta.Admission.Table D) (m : Yuta.Admission.Module D) {t n v}
    (loaded : loadAt T.ready n m t = .ok v) : Holds D true v (m.scope.at_ t) := by
  unfold loadAt withIssued at loaded
  split at loaded
  · rename_i whole
    split at loaded
    · contradiction
    · exact (Direct.execute T m (List.all_eq_true.mp whole) _).answer loaded
  · contradiction

theorem loadRuns (T : Yuta.Admission.Table D) (m : Yuta.Admission.Module D) (whole : Whole m.items)
    {t a u} (ok : TermOK D (Yuta.Admission.scope m.items) t a u) :
    Executes (fun n => loadAt T.ready n m t) (Holds D true · ((Yuta.Admission.scope m.items).at_ t)) := by
  rw [← m.eq] at ok ⊢
  have h := List.all_eq_true.mpr whole
  unfold loadAt withIssued
  simp only [h,dite_eq_left]
  obtain ⟨r,hit⟩ := Direct.issue_complete T.ready m.known ok
  rw [hit]
  exact Direct.execute T m whole r

theorem Agree.load (T : Yuta.Admission.Table D) (m : Yuta.Admission.Module D) (t : Expr) (n l : Nat) :
    Agree (loadAt T.ready n m t) (loadAt T.ready l m t) := by
  unfold loadAt withIssued
  split
  · rename_i whole; split
    · exact .refl
    · exact (Direct.execute T m (List.all_eq_true.mp whole) _).agree n l
  · exact .refl

theorem runs (T : Yuta.Admission.Table D) (m : Yuta.Admission.Module D) (whole : Whole m.items)
    {t a u} (ok : TermOK D (Yuta.Admission.scope m.items) t a u) :
    ∃ v w, (∃ n, ∀ l ≥ n, loadAt T.ready l m t = .ok v) ∧
      Star ((Yuta.Admission.scope m.items).at_ t) w ∧ Compute.settled w = true ∧
      (∀ n w', computeAt n ((Yuta.Admission.scope m.items).at_ t) = .ok w' → w' = w) ∧
      ∀ l b, viewAt (families D.sig) l v = .ok b ↔ payload (families D.sig) l w = .ok b := by
  obtain ⟨v,w,_,p,s,project,unique,ev,_⟩ := Runs.projections (R := reference) (loadRuns T m whole ok).runs
    (Yuta.Typing.rawSN T.ready (m.built.stands T).formed ok.typed)
  exact ⟨v,w,ev,p,s,unique,project⟩

theorem agrees (T : Yuta.Admission.Table D) (mod : Yuta.Admission.Module D) (whole : Whole mod.items)
    {t ty u} (ok : TermOK D (Yuta.Admission.scope mod.items) t ty u) {l n m r v w a b}
    (ev : loadAt T.ready m mod t = .ok v) (hw : computeAt n ((Yuta.Admission.scope mod.items).at_ t) = .ok w)
    (ha : viewAt (families D.sig) l v = .ok a) (hb : payload (families D.sig) r w = .ok b) : a = b := by
  have hv := (loadRuns T mod whole ok).answer ev
  obtain ⟨p,s⟩ := Compute.correct hw
  exact agreeUpto (fun n => viewNext n v) l r a b ha ((shows r hv p s).mpr hb)
end Machine

def Kernel.loadAt (d : Kernel) (n : Nat) (t : Expr) :=
  Machine.loadAt d.log.tabled.table.2.ready n d.module (d.entry t)

def Kernel.load (d : Kernel) := d.loadAt limit

theorem Kernel.runs (d : Kernel) (whole : Yuta.Admission.Whole d.module.items) {t ty}
    (ok : d.accepts t ty = true) :
    ∃ v w, (∃ n, ∀ m ≥ n, d.loadAt m t = .ok v) ∧
      (∀ n w', computeAt n (d.module.scope.at_ (d.entry t)) = .ok w' → w' = w) ∧
      ∀ l b, Machine.viewAt d.families l v = .ok b ↔ payload d.families l w = .ok b := by
  obtain ⟨_,j⟩ := d.acceptedTerm ok
  rw [d.module.eq] at j ⊢
  obtain ⟨v,w,a,_,_,b,c⟩ := Machine.runs d.log.tabled.table.2 d.module whole j
  exact ⟨v,w,a,b,c⟩

#print axioms Machine.runs
#print axioms Machine.agrees
#print axioms Kernel.runs

/-- Running the closed term `t` gives `r`: the kernel computes `r`, and what the
machine shows is what is visible of `r`. The term need not be accepted for this
to have a meaning. What follows when it is, is in `Surface.Witness`. -/
def Kernel.Observed (d : Kernel) (t r : Expr) : Prop :=
  d.answer t = .ok r ∧ ∃ v b,
    d.load t = .ok v ∧ Machine.view d.families v = .ok b ∧ payload d.families limit r = .ok b

private def Kernel.directObservation (d : Kernel) (t : Expr) :=
  Machine.observeAt d.log.tabled.table.2.ready d.module (d.entry t) d.families limit limit

private theorem Kernel.directObservation_eq (d : Kernel) (t : Expr) :
    d.directObservation t = (d.load t >>= Machine.view d.families) :=
  Machine.observeAt_eq ..

/-- The reference value and the check against the payload are proof-only.
The requested normal form still comes from the kernel. -/
def Kernel.observe (d : Kernel) (t : Expr) : E {r // d.Observed t r} :=
  match e : d.directObservation t with
  | .error msg => .error msg
  | .ok b => match answered : d.answer t with
    | .error msg => .error msg
    | .ok r => .ok ⟨r,by
        rw [d.directObservation_eq] at e
        obtain ⟨v,loaded,shown⟩ := Yuta.Metatheory.bindOK.mp e
        have h := Machine.loadHolds d.log.tabled.table.2 d.module
          (t := d.entry t) (n := limit) loaded
        obtain ⟨p,s⟩ := Yuta.Metatheory.Compute.correct answered
        exact ⟨answered,v,b,loaded,shown,(Machine.shows limit h p s).mp shown⟩⟩

theorem Kernel.observe_iff (d : Kernel) (t r : Expr) :
    (∃ b, d.observe t = .ok b ∧ b.val = r) ↔ d.Observed t r := by
  constructor
  · rintro ⟨b,_,rfl⟩
    exact b.property
  · rintro ⟨answered,v,b,loaded,shown,_⟩
    have direct := (d.directObservation_eq t).trans (Yuta.Metatheory.bindOK.mpr ⟨v,loaded,shown⟩)
    unfold observe
    split
    · rename_i e; rw [direct] at e; contradiction
    · split
      · rename_i e; rw [answered] at e; contradiction
      · rename_i _ e
        exact ⟨_,rfl,Except.ok.inj (e.symm.trans answered)⟩

#print axioms Kernel.observe_iff

/-- The reference view is the projection of the kernel normal form.
The actual machine bound suffices whenever loading succeeds. No second
evaluation or assumption of success at the kernel's fixed bound is needed. -/
theorem Kernel.view_safe (d : Kernel) (whole : d.module.items.all (·.body.isSome) = true)
    {t ty v b} (ok : d.accepts t ty = true) (loaded : d.load t = .ok v)
    (shown : Machine.view d.families v = .ok b) :
    ∃ w, payload d.families limit w = .ok b ∧
      ∀ n r, computeAt n (d.module.scope.at_ (d.entry t)) = .ok r → r = w := by
  obtain ⟨_,j⟩ := d.acceptedTerm ok
  rw [d.module.eq] at j
  have h := (Machine.loadRuns d.log.tabled.table.2 d.module (List.all_eq_true.mp whole) j).answer
    (n := limit) loaded
  rw [← d.module.eq] at h
  exact d.view_of_holds ok h shown

#print axioms Kernel.view_safe
end Surface
