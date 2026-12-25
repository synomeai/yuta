import research.M1.Validity
import research.UK3.Resources

namespace M1.Total
open UK2 UK3

theorem stableOfSettled {n} (h : Compute.settled n = true) : StableForm n :=
  fun r => Compute.starSettled r h

theorem stableUnique {a b} (j : Join a b) (l : StableForm a) (r : StableForm b) : a = b := by
  obtain ⟨_,p,q⟩ := j
  exact (l p).trans (r q).symm

theorem shareShape_iff (ds : List String) (t : Expr) :
    shareShape ds t = true ↔ Shareable ds t := by
  cases t with
  | pi k => cases k <;> simp [Shareable,shareShape]
  | sigma b c a e => simp [Shareable,shareShape,shareShape_iff ds a,shareShape_iff ds e]
  | _ => simp [Shareable,shareShape]
termination_by sizeOf t

private def declareOne (x : String × Bool × Family) (d : Env) : E (ForInStep Env) := do
  let next ← if x.2.1 then declareData d x.1 x.2.2 else declare d x.1 x.2.2
  return .yield next

private theorem declareLoop {d out : Env} {xs : List (String × Bool × Family)}
    (h : d.globals = []) (old : Registered d.families) (reg : Registry d.families d.data) (ok : forIn xs d declareOne = .ok out) :
    out.families = xs.reverse ++ d.families ∧ Registry out.families out.data := by
  induction xs generalizing d with
  | nil => simp only [List.forIn_nil,pureOK] at ok; subst out; exact ⟨rfl,reg⟩
  | cons x xs ih =>
    obtain ⟨key,b,f⟩ := x
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨_,a,tail⟩ := ok
    unfold declareOne at a
    have e : ∃ next : Env, next.globals = [] ∧ next.families = (key,b,f)::d.families ∧
        Registered next.families ∧ Registry next.families next.data ∧ forIn xs next declareOne = .ok out := by
      cases b with
      | false =>
        simp only [Bool.false_eq_true,ite_false,bindOK,pureOK,declare] at a
        obtain ⟨_,q,rfl⟩ := a
        obtain ⟨c,rfl⟩ := registerTyped h q old false
        exact ⟨{d with families := (key,false,f)::d.families},h,rfl,c,.opaque reg,tail⟩
      | true =>
        simp only [ite_true,declareData,bindOK,pureOK] at a
        obtain ⟨_,⟨_,q,_,safe,rfl⟩,rfl⟩ := a
        obtain ⟨c,rfl⟩ := registerTyped h q old true
        refine ⟨{d with families := (key,true,f)::d.families,data := key::d.data},h,rfl,c,.data reg ?_,tail⟩
        intro binder mem paid
        obtain ⟨a,comp,shape⟩ := storedEvidence safe mem paid
        obtain ⟨red,n⟩ := Compute.correct comp
        exact ⟨a,red,stableOfSettled n,(shareShape_iff _ _).mp shape⟩
    obtain ⟨next,hg,hf,c,rp,k⟩ := e
    obtain ⟨r,m⟩ := ih hg c rp k
    exact ⟨by simp [r,hf],m⟩

variable {d : Env}

theorem auditRegistry (ok : d.audit true = .ok ()) : Registry d.families d.data := by
  unfold Env.audit at ok
  obtain ⟨_,h,_⟩ := bindOK.mp ok
  unfold Env.rebuild at h
  split at h
  · rw [bindOK] at h
    obtain ⟨p,f,h⟩ := h
    simp only at h
    split at h
    · rename_i sameData
      obtain ⟨w,c⟩ := declareLoop (d := {}) (xs := d.families.reverse) rfl trivial .empty f
      simpa [w,eq_of_beq sameData] using c
    · contradiction
  · contradiction

private theorem sharingEvidence {ds b v} (h : Binder.validate b ds = .ok v) :
    SharingEvidence ds b := by
  intro mode
  unfold Binder.validate at h
  have test : (b.mode == .pass .reuse || b.mode == .pass .ghostReuse) = true := by
    rcases mode with e|e <;> simp [e]
  simp only [test,ite_true,bindOK] at h
  obtain ⟨a,comp,shape⟩ := h
  split at shape
  · rename_i good
    obtain ⟨red,n⟩ := Compute.correct comp
    exact ⟨a,red,stableOfSettled n,(shareShape_iff _ _).mp good⟩
  · contradiction

private theorem forInAll {α β : Type} {xs : List α} {init out : β} {fn : α → β → E (ForInStep β)}
    (ok : forIn xs init fn = .ok out) (P : α → Prop)
    (step : ∀ a b r, fn a b = .ok r → P a ∧ ∃ y, r = .yield y) : ∀ x ∈ xs, P x := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨r,x,tail⟩ := ok
    obtain ⟨p,_,rfl⟩ := step a init r x
    exact List.forall_mem_cons.mpr ⟨p,ih tail⟩

theorem auditDefinitions (ok : d.audit true = .ok ()) :
    Definitions {d with globals := []} d.globals := by
  obtain ⟨out,h⟩ := Delta.familyPrefix ok
  let base := {d with globals := []}
  suffices aux : ∀ (xs : List Entry) es, Definitions base es →
      forIn xs {base with globals := es} Delta.extendOne = .ok out →
      Definitions base (xs.reverse ++ es) by
    simpa using aux _ [] .empty h
  intro xs
  induction xs with
  | nil => exact fun _ a _ => a
  | cons e xs ih =>
    intro es prev loop
    rw [List.forIn_cons,bindOK] at loop
    obtain ⟨_,x,tail⟩ := loop
    unfold Delta.extendOne at x
    cases src : e.source with
    | moduleInput | external => rw [src] at x; contradiction
    | definition body =>
      simp only [src,Bool.not_true,Bool.false_eq_true,ite_false,bindOK] at x
      obtain ⟨_,check,eq⟩ := x
      cases eq
      obtain ⟨fresh,_,rfl⟩ := Delta.extendInfo check src
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
      apply ih _ _ tail
      unfold Env.extend at check
      simp only [src] at check
      split at check
      · contradiction
      simp only [bindOK,pureOK] at check
      obtain ⟨_,j,_,v,_,val,_,p,_,same,_,loopOK,_⟩ := check
      obtain ⟨i,u⟩ := discardOK.mp v
      refine .define prev fresh src ⟨i,(sound _ _ j).conv (level u)⟩ (convert (sound _ _ p) same)
        (sharingEvidence val) ⟨_,counts _ _ p,?_⟩
      unfold CapturesOnlyReusable
      apply forInAll loopOK
      intro z init result step
      cases init
      split at step
      · split at step
        · rename_i many
          rw [bindOK] at step
          obtain ⟨_,fits,eq⟩ := step
          exact ⟨fun _ => ⟨eq_of_beq many,UK3.closed fits⟩,_,(pureOK.mp eq).symm⟩
        · contradiction
      · rename_i unused
        simp at unused
        exact ⟨fun used => (used unused).elim,_,(pureOK.mp step).symm⟩

private theorem localTel_iff (n : Nat) (g : Ctx) : scopedTel n g = true ↔ LocalTel n g := by
  induction g generalizing n with
  | nil => simp [scopedTel,LocalTel]
  | cons b bs ih => simp [scopedTel,LocalTel,Fixed,fixedAt,ih]

theorem scope_iff : d.scoped = true ↔ LocalDeclarations d := by
  simp only [Env.scoped,LocalDeclarations,Bool.and_eq_true,List.all_eq_true,familyScoped,
    rowClosed,localTel_iff,fixedAt,Fixed,beq_iff_eq]

theorem auditSound (ok : d.audit true = .ok ()) : ValidEnv d :=
  ⟨scope_iff.mp (Env.auditScoped ok),auditRegistered ok,auditRegistry ok,auditDefinitions ok⟩

#print axioms auditSound
end M1.Total
