import research.Memory.Supply
namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Admission
open YutaUsage (Fits Q rank)
variable {s : Yuta.Typing.Sig} {b c : Book} {g : Ctx} {σ : Sub} {r : Rho}
  {f l : ReadsAt} {u v : Uses} {x : Slot} {val : Value} {t A : Expr} {i : Nat} {m : YutaUsage.Grant}

theorem Stock.flip (q : Stock s b g σ r (plus u v) (fun i => f i || l i)) :
    Stock s b g σ r (plus v u) (fun i => l i || f i) := by
  rw [plusComm,show (fun i => l i || f i) = fun i => f i || l i by funext; rw [Bool.or_comm]]
  exact q

theorem weighted (on : m.live = true) (mask : Mask u f) : Mask (times m.weight u) f := by
  intro i
  have e := weightMask m ((u i).get 1) _ (fun _ => mask i)
  rw [on,Bool.true_and] at e
  exact e

theorem Stock.unscale (q : Stock s b g σ r (times m.weight u) f) :
    Stock s b g σ r u f := by
  refine ⟨q.size,?_⟩
  intro i hit
  obtain ⟨x,a,e,j,l,h,p,z,w⟩ := q.read i hit
  refine ⟨x,a,e,j,l,h,p,z,?_⟩
  intro lin
  have eq : m.weight.get 1 * (u i).get 1 = 1 := w lin
  generalize m.weight.get 1 = q at *
  generalize (u i).get 1 = h at *
  cases q <;> cases h <;> first | rfl | contradiction

theorem Stock.skip (off : m.live = false) (q : Stock s b g σ r (plus (times m.weight u) v) f) :
    Stock s b g σ r v f := by
  refine ⟨q.size,?_⟩
  intro i hit
  obtain ⟨x,a,e,j,l,h,p,z,w⟩ := q.read i hit
  refine ⟨x,a,e,j,l,h,p,z,?_⟩
  intro lin
  have eq : m.weight.get 1 * (u i).get 1 + (v i).get 1 = 1 := w lin
  have zero : m.weight.get 1 = 0 := by
    rw [YutaUsage.Grant.runtime_eq]; exact of_decide_eq_true (by simpa [YutaUsage.Grant.live] using off)
  rw [zero,YutaUsage.Rig.zm,YutaUsage.Rig.za] at eq
  exact eq

inductive Bound (s : Yuta.Typing.Sig) (b : Book) (m : YutaUsage.Grant) (t : Expr) : Option Slot → Prop where
  | skip : m.live = false → Bound s b m t none
  | keep {v : Value} : m.live = true → Points b v t → Shareable (shareAt s b.ty) m v → Bound s b m t (some ⟨m,v⟩)

theorem runtimeOnce (fits : Fits m (u 0)) (h : m.runtime = .once) : (u 0).get 1 = 1 := by
  have k := fits 1
  rw [YutaUsage.Grant.runtime_eq,h,YutaUsage.Grant.low,h] at k
  change rank (1 : Q) ≤ rank ((u 0).get 1) ∧ rank ((u 0).get 1) ≤ rank (1 : Q) at k
  generalize (u 0).get 1 = a at *
  cases a <;> revert k <;> decide

theorem Bound.push {o} (q : Bound s b m t o) (mask : Mask u f) (fits : Fits m (u 0))
    (st : Stock s b g σ r (tail u) (fun i => f (i+1))) :
    Stock s b (⟨m,A⟩::g) (Yuta.Metatheory.Sub.put σ t) (o::r) u f := by
  refine ⟨by simp [st.size],?_⟩
  intro i hit
  cases i with
  | succ i => exact st.read i hit
  | zero =>
    cases q with
    | skip off =>
      have le := (fits 1).2
      have lt : m.weight.get 1 = 0 := by
        rw [YutaUsage.Grant.runtime_eq]; exact of_decide_eq_true (by simpa [YutaUsage.Grant.live] using off)
      rw [lt] at le
      have e : (u 0).get 1 = 0 := by
        generalize (u 0).get 1 = a at *
        cases a <;> first | rfl | contradiction
      simp [(mask 0).1 e] at hit
    | keep on p allow =>
      exact ⟨_,_,rfl,rfl,rfl,on,p,allow,runtimeOnce fits⟩

theorem Bound.clear {o} (q : Bound s b m t o) (mask : Mask u f) (fits : Fits m (u 0)) :
    Clear [if f 0 then o.map retire else o] := by
  intro x mem
  cases q with
  | skip => simp at mem
  | keep on =>
    have lin : m.runtime = .once → f 0 = true := fun h => (mask 0).2 (runtimeOnce fits h)
    rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction
      | (rw [lin rfl] at mem; simp [retire,YutaUsage.Grant.linear,YutaUsage.Grant.mixed] at mem; subst x; exact .inr rfl)
      | (cases e : f 0 <;> simp [e,retire,YutaUsage.Grant.reuse] at mem <;> subst x <;> exact .inl rfl)

theorem Stock.captured (q : Stock s b g σ r u f) {i : Nat} {x : Slot}
    (e : (selectEnv f r)[i]? = some (some x)) :
    ∃ a, g[i]? = some a ∧ x.mode = a.mode ∧ x.mode.live = true ∧ Points b x.val (σ i) ∧
      Shareable (shareAt s b.ty) x.mode x.val ∧ (x.mode.runtime = .once → (u i).get 1 = 1) := by
  obtain ⟨hit,get⟩ := Yuta.Memory.selected e
  obtain ⟨_,a,get',rest⟩ := q.read i hit
  cases get.symm.trans get'
  exact ⟨a,rest⟩

theorem Stock.clear (q : Stock s b g σ r u f) : Clear (burn f (selectEnv f r)) := by
  intro x mem
  obtain ⟨i,e⟩ := List.mem_iff_getElem?.mp mem
  rw [burn_at] at e
  cases z : (selectEnv f r)[i]? with
  | none => simp [z] at e
  | some o =>
    cases o with
    | none => cases a : f i <;> simp [z,a] at e
    | some y =>
      have hit := (Yuta.Memory.selected z).1
      rw [hit,z] at e
      simp at e
      subst x
      obtain ⟨_,_,_,live,_⟩ := q.captured z
      obtain ⟨m,v⟩ := y
      change m.live = true at live
      obtain ⟨_,h⟩ := liveFetch live v
      cases h <;> simp [retire,show (1 : Q) = .once from rfl,linear,reuse,YutaUsage.Grant.linear,YutaUsage.Grant.reuse,YutaUsage.Grant.mixed]

end Yuta.Memory
