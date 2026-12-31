import InlineRelease
import TicketRoute

/-! Specialize the existing linear resource laws to binder identities.
The Rho and usage vectors in this proof are ghost data. The stored IDs
are de Bruijn indices, never heap addresses. -/
open UK2 UK3 Yuta.Memory Arena Arena.Conserve
open InlineRelease (Guard chosen)

namespace TicketSplit
def env (js : List Nat) : Rho := js.map fun j => some ⟨linear,.ptr j⟩
def tag (j : Nat) := [j]
def pay (p : Nat → Bool) : List Nat → Uses
  | [] => UK3.zero
  | j::js => UK3.push (if p j then 1 else 0) (pay p js)

theorem exact (p : Nat → Bool) (js : List Nat) :
    due tag (pay p js) (env js) = js.filter p ∧
    rights tag (residual (pay p js) (env js)) = js.filter (fun j => !(p j)) ∧
    rights tag (env js) = js := by
  induction js with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons j js ih =>
    have h : residual (pay p (j::js)) (env (j::js)) =
        some (if p j then retire ⟨linear,.ptr j⟩ else ⟨linear,.ptr j⟩) ::
        residual (pay p js) (env js) := by
      rw [pay]; cases p j <;> rfl
    rw [h,rightsSome]
    change due tag (pay p (j::js)) (some ⟨linear,.ptr j⟩ :: env js) = _ ∧
      _ ∧ rights tag (some ⟨linear,.ptr j⟩ :: env js) = _
    rw [rightsSome,due,pay]
    have tt (a : YutaUsage.D) : tail (UK3.push a (pay p js)) = pay p js := rfl
    rw [tt,ih.1,ih.2.1,ih.2.2]
    cases hp : p j <;> simp [Flow.part,tag,retire,hp,UK3.push] <;> exact ⟨rfl,rfl⟩

-- Definitionally the same predicate as Audit.gate, without importing the audit suite.
def gate (g t : Guard) : Guard × Guard :=
  (fun path => !t path && g path,fun path => t path && g path)

theorem specialize (sc g t) :
    let ids := chosen sc g
    let p := fun j => !(t (ContextRelease.routes sc j))
    let u := pay p ids
    chosen sc (gate g t).1 = due tag u (env ids) ∧
    chosen sc (gate g t).2 = rights tag (residual u (env ids)) ∧
    (chosen sc (gate g t).1 ++ chosen sc (gate g t).2).Perm ids := by
  intro ids p u
  obtain ⟨a,b,c⟩ := exact p ids
  have h := budget tag u (env ids)
  unfold u at *
  rw [a,b,c] at h
  rw [a,b]
  have l : chosen sc (gate g t).1 = ids.filter p := by
    simp [ids,chosen,gate,p,List.filter_filter]
  have r : chosen sc (gate g t).2 = ids.filter (fun j => !(p j)) := by
    simp [ids,chosen,gate,p,List.filter_filter]
  exact ⟨l,r,by rw [l,r]; exact h⟩

theorem split (p : Nat → Bool) (js : List Nat) :
    plus (pay p js) (pay (fun j => !(p j)) js) = pay (fun _ => true) js := by
  induction js with
  | nil => exact zeroPlus _
  | cons j js ih =>
    funext i
    cases i with
    | zero =>
      rw [pay,pay,pay]
      cases p j
      · exact YutaUsage.Rig.za _
      · change (1 : YutaUsage.D) + 0 = 1
        rw [YutaUsage.Rig.ac,YutaUsage.Rig.za]
    | succ i => exact congrFun ih i

theorem exclusive (p : Nat → Bool) (js : List Nat) (i : Nat) (h : i < js.length) :
    let u := pay p js
    let v := pay (fun j => !(p j)) js
    ((u i).get 1 = 1 ∧ (v i).get 1 = 0) ∨ ((u i).get 1 = 0 ∧ (v i).get 1 = 1) := by
  intro u v
  apply OneContext.routeOnce
  unfold u v
  rw [split]
  clear u v
  induction js generalizing i with
  | nil => simp at h
  | cons j js ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

theorem reuseZero (f : Nat → List Nat) (u : Uses) (j : Nat) :
    due f u [some ⟨reuse,.ptr j⟩] = [] := by
  simp [due,reuse,linear]

#print axioms specialize
#print axioms exclusive
#print axioms reuseZero
end TicketSplit
