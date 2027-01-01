import Yuta.Ownership_Memory_Split
namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Admission
open YutaUsage (rank Q)
variable {s : Yuta.Typing.Sig} {b c : Book} {g : Ctx} {σ : Sub} {r : Rho}
  {all arm : ReadsAt} {u v : Uses} {cost : Nat} {ms : List YutaUsage.Grant}

def Reserve (s : Yuta.Typing.Sig) (b : Book) (g : Ctx) (σ : Sub) (r : Rho)
    (u : Uses) (f : ReadsAt) (n : Nat) :=
  (n = 0 → Clear r) ∧
  (0 < n → Stock s b g σ r u f ∧ Clear (burn f r) ∧
    (1 < n → burn f r = r))

theorem Reserve.ext (a : Reserve s b g σ r u all cost) (e : Ext b c) :
    Reserve s c g σ r u all cost := by
  refine ⟨a.1,fun pos => ⟨((a.2 pos).1.ext e),(a.2 pos).2⟩⟩

theorem Reserve.take {w : Nat} (a : Reserve s b g σ r u all (w + cost)) (live : 0 < w) :
    Stock s b g σ r u all ∧ Reserve s b g σ (burn all r) u all cost := by
  obtain ⟨st,cl,same⟩ := a.2 (by omega)
  refine ⟨st,fun _ => cl,?_⟩
  intro pos
  have eq := same (by omega)
  rw [eq]
  exact ⟨st,cl,fun _ => eq⟩

theorem paysOne {i} (pay : Pays ms v u) (one : (u i).get 1 = 1) :
    rank ((v i).get 1) + descentCost ms 1 = 1 := by
  have p := pay i 1
  rw [one] at p
  simpa [rank] using p (by decide)

theorem branchReady (st : Stock s b g σ r u all)
    (part : ∀ i, arm i = true → all i = true) (pay : Pays ms v u) (mask : Mask v arm) :
    Stock s b g σ (selectEnv all r) v arm ∧
    Reserve s b g σ (burn arm (selectEnv all r)) u all (descentCost ms 1) := by
  have sub := st.selected
  have linearHit : ∀ i, (u i).get 1 = 1 → arm i = true →
      (v i).get 1 = 1 ∧ descentCost ms 1 = 0 := by
    intro i eq hit
    have z := paysOne pay eq
    have nz : (v i).get 1 ≠ 0 := fun e => by simp [(mask i).1 e] at hit
    generalize (v i).get 1 = q at *
    cases q with
    | none => exact (nz rfl).elim
    | once => exact ⟨rfl,by change 1 + _ = 1 at z; omega⟩
    | many => change 2 + _ = 1 at z; omega
  constructor
  · refine ⟨sub.size,?_⟩
    intro i hit
    obtain ⟨x,a,get,atA,m,h,p,z,w⟩ := sub.read i (part i hit)
    exact ⟨x,a,get,atA,m,h,p,z,fun lin => (linearHit i (w lin) hit).1⟩
  have effect : ∀ i x, (selectEnv all r)[i]? = some (some x) →
      (descentCost ms 1 = 0 → (if arm i then retire x else x) = retire x) ∧
      (0 < descentCost ms 1 → (if arm i then retire x else x) = x) ∧
      (1 < descentCost ms 1 → retire x = x) := by
    intro i x get
    obtain ⟨_,_,_,_,_,_,one⟩ := st.captured get
    by_cases lin : x.mode.runtime = .once
    · have z := paysOne pay (one lin)
      constructor
      · intro zero
        have e : (v i).get 1 = 1 := by
          generalize (v i).get 1 = k at *
          cases k <;> first | rfl | (simp only [rank] at z; omega)
        simp [(mask i).2 e]
      · refine ⟨fun pos => ?_,fun h => by omega⟩
        cases hit : arm i
        · rfl
        · have := (linearHit i (one lin) hit).2
          omega
    · simp [retire,lin]
  constructor
  · intro zero
    suffices burn arm (selectEnv all r) = burn all (selectEnv all r) by rw [this]; exact st.clear
    apply List.ext_getElem?
    intro i
    rw [burn_at,burn_at]
    cases z : (selectEnv all r)[i]? with
    | none => simp
    | some x =>
      cases x with
      | none => simp
      | some x =>
        rw [(selected z).1]
        have e := (effect _ _ z).1 zero
        cases h : arm i <;> simp [h] at e ⊢
        exact e
  · intro pos
    have unchanged (f : ReadsAt)
        (q : ∀ i x, (selectEnv all r)[i]? = some (some x) → f i = true → retire x = x) :
        burn f (selectEnv all r) = selectEnv all r := by
      apply List.ext_getElem?
      intro i
      rw [burn_at]
      split
      · rename_i hit
        cases e : (selectEnv all r)[i]? with
        | none => rfl
        | some x => cases x with
          | none => rfl
          | some x => simp [q _ _ e hit]
      · rfl
    rw [unchanged arm (by
      intro i x e hit
      simpa [hit] using (effect _ _ e).2.1 pos)]
    exact ⟨sub,st.clear,fun many => unchanged all (fun i x e _ => (effect i x e).2.2 many)⟩

end Yuta.Memory
