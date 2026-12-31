import Yuta.Kernel.Dependencies

/-! Factoring a typed substitution through the checked, placed judgment.
The substitution may have an open codomain. No enumeration of its values
or comparison of printed results is involved. -/
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr

/-- Restrict a simultaneous substitution to the original indices retained
by projection. Out-of-range entries are irrelevant for typed terms. -/
def gather (ids : List Nat) (s : Sub) : Sub :=
  fun i => ((ids[i]?).map s).getD (.var 0)

private theorem skipIndex (ids : List Nat) (s : Sub) :
    gather (ids.map Nat.succ) s = gather ids (s ∘ Nat.succ) := by
  funext i
  simp [gather,Option.map_map]

private theorem gatherAt (g : Ctx) (m : Nat) (s : Sub) (i : Nat)
    (bit : m.testBit i = true) (lt : i < g.length) :
    run (gather (dependencies g m) s) ((shrinkCtx g m).2 i) = s i := by
  induction g generalizing i m s with
  | nil => simp at lt
  | cons b g ih =>
    simp only [shrinkCtx_cons,dependencies_cons]
    split
    · cases i with
      | zero => simp [up,gather]
      | succ i =>
        simp only [up,runTail]
        rw [show ∀ ids, gather (0 :: ids) s ∘ Nat.succ = gather ids s from fun _ => rfl,
          skipIndex]
        exact ih _ (s ∘ Nat.succ) i (by simp [Nat.testBit_or,Nat.testBit_shiftRight,
          Nat.add_comm 1,bit]) (Nat.lt_of_succ_lt_succ lt)
    · rw [skipIndex]
      cases i with
      | zero => contradiction
      | succ i =>
        exact ih _ (s ∘ Nat.succ) i
          (by simp [Nat.testBit_shiftRight,Nat.add_comm 1,bit]) (Nat.lt_of_succ_lt_succ lt)

theorem Types.factor {R : Resolution} {d : Sig} {g t a m} (j : TypesWith R d g t a) (s : Sub)
    (cover : On (fun i => Nat.testBit m i = true) (footprint t)) :
    run (gather (dependencies g m) s) (run (shrinkCtx g m).2 t) = run s t := by
  rw [runRun]
  exact Types.agreeOn j fun i bit => gatherAt g m s i (cover i bit)

/-- Restriction transports any judgment on the images. Only the source
context must be formed, to reindex the types of retained declarations. -/
theorem _root_.Yuta.Metatheory.ContextMap.restrict {J s g h} (μ : ContextMap J s g h)
    {R : Resolution} {d : Sig} (w : FormedFor (TypesWith R d) g) (m : Nat) :
    ContextMap J (gather (dependencies g m) s) (shrinkCtx g m).1 h := by
  induction w generalizing s m with
  | nil => exact ContextMap.empty
  | @cons g l b _ ty ih =>
    obtain ⟨tail,head⟩ := ContextMap.cons_iff.mp μ
    simp only [dependencies_cons,shrinkCtx_cons]
    split
    · let n := m >>> 1 ||| footprint b.ty
      change ContextMap J (gather (0 :: (dependencies g n).map Nat.succ) s)
        (onBinder (shrinkCtx g n).2 b :: (shrinkCtx g n).1) h
      rw [ContextMap.cons_iff]
      change ContextMap J (gather ((dependencies g n).map Nat.succ) s) _ _ ∧
        J h (s 0) (run (gather ((dependencies g n).map Nat.succ) s) (run (shrinkCtx g n).2 b.ty))
      rw [skipIndex,Types.factor ty (s ∘ Nat.succ) (m := n) (fun i bit => by simp [n,Nat.testBit_or,bit])]
      exact ⟨ih tail n,head⟩
    · rw [skipIndex]
      exact ih tail _
end Yuta.Typing

namespace Yuta.Admission
open Yuta.Typing Yuta.Term Yuta.Metatheory

/-- The same restricted substitution recovers both sides of the judgment,
including variables occurring only in the annotation. -/
theorem CheckedTerm.instantiate {D S t a} (j : CheckedTerm D S t a) (s : Sub) :
    let (ids,_,x,A) := j.projectCtx
    (run (Yuta.Typing.gather ids s) x, run (Yuta.Typing.gather ids s) A) = (run s (S.at_ t), run s (S.at_ a)) := by
  obtain ⟨⟨_,ty⟩,_,_,body⟩ := j
  let m := S.roots t a
  exact Prod.ext (Types.factor body.typed (m := m) s (fun i bit => by
    simp [m,Scope.roots,Nat.testBit_or,bit]))
    (Types.factor ty (m := m) s (fun i bit => by simp [m,Scope.roots,Nat.testBit_or,bit]))

private theorem originAt (g : Ctx) (m i : Nat) {a : Binder}
    (e : (shrinkCtx g m).1[i]? = some a) :
    ∃ k b, (dependencies g m)[i]? = some k ∧ g[k]? = some b ∧ a.mode = b.mode := by
  induction g generalizing m i with
  | nil => change ([] : Ctx)[i]? = some _ at e; simp at e
  | cons b g ih =>
    simp only [dependencies_cons,shrinkCtx_cons] at e ⊢
    split at e <;> rename_i bit
    · rw [ite_eq_left bit]
      cases i with
      | zero => simp at e; subst a; exact ⟨0,b,rfl,rfl,rfl⟩
      | succ i =>
        obtain ⟨k,c,p,q,u⟩ := ih _ i e
        exact ⟨k+1,c,by simp [p],q,u⟩
    · rw [ite_eq_right bit]
      obtain ⟨k,c,p,q,u⟩ := ih _ i e
      exact ⟨k+1,c,by simp [p],q,u⟩

theorem Moved.restrict {D s g h} (μ : Moved D s g h) (w : Formed D.sig g) (m : Nat) :
    Moved D (Yuta.Typing.gather (dependencies g m) s) (shrinkCtx g m).1 h := by
  refine ⟨ContextMap.restrict μ.typed w m,μ.formed,?_,?_⟩
  · intro i copied
    unfold marks at copied
    split at copied
    · rename_i a e
      obtain ⟨k,b,p,q,u⟩ := originAt g m i e
      simp only [Yuta.Typing.gather,p,Option.map_some,Option.getD_some]
      exact μ.images k (by simpa [marks,q,← u] using copied)
    · contradiction
  · intro i lt
    obtain ⟨k,b,p,q,_⟩ := originAt g m i (List.getElem?_eq_getElem lt)
    simp only [Yuta.Typing.gather,p,Option.map_some,Option.getD_some]
    exact μ.shown k (List.getElem?_eq_some_iff.mp q).choose
end Yuta.Admission
