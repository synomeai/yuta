import Yuta.Surface.Tables

/-! Steps of the second reading that only look: they change nothing, and stop
only with a message. -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open YutaUsage (Mode)
open _root_.Param (Sig Declared Decl)

variable {α β : Type} {x : R α}
abbrev Looks (x : R α) : Prop := Quiet x fun _ _ _ => True
theorem Looks.bind {f : α → R β} (h : Looks x) (k : ∀ r, Looks (f r)) : Looks (x >>= f) := Quiet.bind h fun r => (k r).weaken fun _ _ _ _ _ => trivial
theorem Quiet.looks {A} (h : Quiet x A) : Looks x := h.weaken fun _ _ _ _ => trivial
theorem Looks.pure (r : α) : Looks (pure r : R α) := Quiet.pure fun _ _ => trivial
/-- What it gives is what it gives. -/
theorem Looks.run (h : Looks x) : Quiet x fun v c r => x v c = .ok (r,c) :=
  fun v c => ⟨fun r d q => by obtain ⟨rfl,_⟩ := (h v c).1 r d q; exact ⟨rfl,q⟩,(h v c).2⟩

theorem Looks.forIn {f : α → β → R (ForInStep β)} (h : ∀ a b, Looks (f a b)) : ∀ (xs : List α) b, Looks (forIn xs b f)
  | [],b => by rw [List.forIn_nil]; exact .pure _
  | x::xs,b => by
    rw [List.forIn_cons]
    refine (h x b).bind fun r => ?_
    cases r with
    | done => exact .pure _
    | yield => exact Looks.forIn h xs _
theorem Looks.mapM {f : α → R β} (h : ∀ a, Looks (f a)) : ∀ (xs : List α), Looks (xs.mapM f)
  | [] => by rw [List.mapM_nil]; exact .pure _
  | x::xs => by rw [List.mapM_cons]; exact (h x).bind fun _ => (Looks.mapM h xs).bind fun _ => .pure _
theorem Looks.map {f : α → β} (h : Looks x) : Looks (f <$> x) := by
  rw [← bind_pure_comp]; exact h.bind fun _ => .pure _

macro "looks" : tactic => `(tactic| repeat first
  | with_reducible first
    | assumption | refine Looks.bind ?_ fun _ => ?_ | refine Looks.map ?_
    | exact .pure _ | exact .wrong | exact .stop | split
  | exact .pure _ | exact .wrong | exact .stop | exact .deep | exact Quiet.pure fun _ _ => trivial
  | exact Quiet.looks .read | exact Quiet.looks .get | exact Quiet.looks (.ofE _) | exact Quiet.looks (.settle _) | assumption
  | refine Looks.bind ?_ fun _ => ?_ | refine Looks.map ?_ | split | (intros; assumption))

theorem typeNamedLooks (x) : Looks (typeNamed x) := by
  unfold typeNamed
  refine .bind (Quiet.looks .read) fun v => .bind (.forIn (fun a b => ?_) _ _) fun _ => ?_
  · looks
  · dsimp only; looks
theorem instNamedLooks (p t) : Looks (instNamed p t) := by unfold instNamed; looks
theorem instNamedIn (p t) : Quiet (instNamed p t) fun v _ i => i ∈ v.w.insts := by
  unfold instNamed
  refine Quiet.read.bind fun v => ?_
  split
  · rename_i e; exact .pure fun _ _ q => q ▸ List.mem_of_find?_eq_some e
  · exact .wrong
theorem refIsInfoLooks (p) : ∀ t, Looks (refIsInfo p t)
  | .pair b c x y => by have := refIsInfoLooks p x; have := refIsInfoLooks p y; unfold refIsInfo; looks
  | .fn .. => by unfold refIsInfo; looks
  | .mk .. => by have := instNamedLooks p; unfold refIsInfo; looks
theorem isInfoLooks : ∀ n e, Looks (isInfo n e)
  | 0,_ => .deep
  | n+1,e => by
    have ih := isInfoLooks n
    unfold isInfo
    split
    · looks
    · refine .bind ?_ fun _ => ?_
      · rename_i a _
        cases a.ty with
        | none => exact .pure _
        | some t => exact ih t
      · exact (ih _).bind fun _ => .pure _
    · looks
    · exact ih _
    · refine .bind (Quiet.looks .read) fun v => ?_
      split
      · exact refIsInfoLooks _ _
      · exact (typeNamedLooks _).bind fun _ => .pure _
    · looks
theorem modeOfLooks (u e l) : Looks (modeOf u e l) := by
  have := isInfoLooks deep e
  unfold modeOf; looks
theorem refOfLooks : ∀ n e, Looks (refOf n e)
  | 0,_ => .deep
  | n+1,e => by
    have ih := refOfLooks n
    have given : ∀ t : Syn, Looks (do
        let some r ← refOf n t | Reread.wrong t.pos "expected a type"
        return r) := fun t => by
      refine .bind (ih t) fun _ => ?_
      looks
    have one : ∀ (a : Param) (rest : Syn), Looks (do
        let given := fun (t : Syn) => do
          let some r ← refOf n t | Reread.wrong t.pos "expected a type"
          return r
        let some t := a.ty | Reread.wrong a.pos "missing type"
        if rest.dependsOn a.name then Reread.wrong a.pos "a type argument depends on a value"
        return (← modeOf a.usage t false,← given t)) := fun a rest => by
      have := modeOfLooks a.usage
      dsimp only
      split
      · split
        · exact .bind .wrong fun _ => (this _ _).bind fun _ => (given _).bind fun _ => .pure _
        · exact (this _ _).bind fun _ => (given _).bind fun _ => .pure _
      · exact .wrong
    unfold refOf
    dsimp only
    split
    · refine .bind (Quiet.looks .read) fun v => ?_
      split
      · looks
      · refine .bind (typeNamedLooks _) fun _ => ?_
        split
        · exact .bind (.mapM given _) fun _ => .pure _
        · looks
    · exact .bind (one _ _) fun _ => .bind (modeOfLooks _ _ _) fun _ => .bind (given _) fun _ => .pure _
    · exact .bind (one _ _) fun _ => .bind (given _) fun _ => .pure _
    · looks
theorem rowOfLooks (a) : Looks (rowOf a) := by unfold rowOf; looks
theorem withinLooks {vars} (h : Looks x) : Looks (Reread.within vars x) := fun v c => h {v with vars := vars ++ v.vars} c
theorem equalityLooks (p a) : Looks (equalityAt p a) := by
  have := rowOfLooks a
  unfold equalityAt; looks
theorem equationLooks (p m a) : Looks (equation p m a) := by unfold equation; looks
end Surface.Reread
