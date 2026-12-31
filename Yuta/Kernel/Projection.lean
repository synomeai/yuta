import Yuta.Kernel.Dependencies

/-! Factoring a typed substitution through the checked, placed judgment.
The substitution may have an open codomain. No enumeration of its values
or comparison of printed results is involved. -/
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr

private def SameAt (n : Nat) (s r : Sub) (i : Nat) := i < n → s i = r i

private theorem underBinder {s r : Sub} {n m : Nat}
    (h : On (SameAt n s r) (m >>> 1)) : On (SameAt (n+1) (up s) (up r)) m :=
  h.shift ⟨fun _ => rfl,fun _ eq lt => by simp only [up,eq (Nat.lt_of_succ_lt_succ lt)]⟩

/-- Simultaneously for derivations, instantiations and all branches.
The type in a conversion rule need not be well formed, so agreement on
an annotation will be obtained from its own derivation. -/
theorem Types.agree {d : Sig} {g t a} (j : Types d g t a) {s r : Sub}
    (same : On (fun i => i < g.length → s i = r i) (footprint t)) :
    run s t = run r t := by
  change On (SameAt g.length s r) _ at same
  induction j using Types.induct
    (motive_2 := fun g _ _ xs _ => ∀ {s r}, On (SameAt g.length s r) (footprint.all xs) →
      xs.map (run s) = xs.map (run r))
    (motive_3 := fun g _ _ _ _ _ cs _ => ∀ {s r}, ∀ z ∈ cs,
      On (SameAt g.length s r) (footprint z.2.2) → run s z.2.2 = run r z.2.2)
    generalizing s r with
  | var e =>
    rw [footprint,On.var] at same
    exact (runVar ..).trans ((same (List.getElem?_eq_some_iff.mp e).choose).trans (runVar ..).symm)
  | global | univ => simp
  | pi _ _ l b | lam _ _ l b | sigma _ _ l b =>
    rw [footprint,On.union] at same
    simp only [runPi,runLam,runSigma,l same.1,b (underBinder same.2)]
  | app _ _ _ l b =>
    rw [footprint,On.union] at same
    have z := b (On.union.mpr ⟨same.2,On.zero⟩)
    simp only [List.map_cons,List.map_nil,List.cons.injEq] at z
    rw [runApp,runApp,l same.1,z.1]
  | pack _ _ _ l b =>
    simp only [footprint,On.union] at same
    have z := b (On.union.mpr ⟨same.1.2,On.union.mpr ⟨same.2,On.zero⟩⟩)
    simp only [List.map_cons,List.map_nil,List.cons.injEq] at z
    rw [runPack,runPack,l same.1.1,z.1,z.2.1]
  | split _ _ _ _ x m b =>
    simp only [footprint,On.union] at same
    have u := same.2
    rw [show 2 = 1+1 by rfl,Nat.shiftRight_add] at u
    rw [runSplit,runSplit,x same.1.1,m (underBinder same.1.2),b (underBinder (underBinder u))]
  | fam _ _ h | intro _ _ _ h =>
    rw [footprint] at same
    simp only [runFam,runIntro,h same]
  | @elim key f g x ty ix m l routes bs _ hl hb _ _ _ _ _ _ hx hm hs =>
    simp only [footprint,On.union] at same
    rw [runElim,runElim,hx same.2,hm same.1.1]
    congr 1
    apply List.map_congr_left
    intro b h
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    subst b
    have lf : i < f.shape.rows.zipIdx.length := by simp; omega
    exact hs (f.shape.rows.zipIdx[i],routes[i],bs[i])
      (List.mem_iff_getElem.mpr ⟨i,by simp; omega,by simp⟩)
      (same.1.2.mem (List.getElem_mem hi))
  | conv _ _ ih => exact ih same
  | nil => intros; rfl
  | cons _ _ h t =>
    rename_i same
    rw [footprint.all,On.union] at same
    simp only [List.map_cons,h same.1,t same.2]
  | empty => intros; contradiction
  | branch _ _ _ _ h t =>
    rename_i s r z mem agree
    rcases List.mem_cons.mp mem with rfl | rest
    · exact h agree
    · exact t z rest agree

/-- Restrict a simultaneous substitution to the original indices retained
by projection. Out-of-range entries are irrelevant for typed terms. -/
def gather (ids : List Nat) (s : Sub) : Sub :=
  fun i => ((ids[i]?).map s).getD (.var 0)

private theorem skipIndex (ids : List Nat) (s : Sub) :
    gather (ids.map Nat.succ) s = gather ids (s ∘ Nat.succ) := by
  funext i
  simp [gather,Option.map_map]

private theorem tailLift (s : Sub) (n : Nat) (t : Expr) :
    run s (lift (n+1) t) = run (s ∘ Nat.succ) (lift n t) := by
  rw [← runShift,← runShift,runRun,runRun]
  simp only [Function.comp_def,runVar,Nat.add_assoc,Nat.succ_eq_add_one]

private theorem unlift (s : Sub) (t : Expr) :
    run s (lift 1 t) = run (s ∘ Nat.succ) t := by
  simpa [lift_zero] using tailLift s 0 t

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
        simp only [up,unlift]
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

theorem Types.factor {d : Sig} {g t a m} (j : Types d g t a) (s : Sub)
    (cover : On (fun i => Nat.testBit m i = true) (footprint t)) :
    run (gather (dependencies g m) s) (run (shrinkCtx g m).2 t) = run s t := by
  rw [runRun]
  exact j.agree fun i bit => gatherAt g m s i (cover i bit)

private theorem mapsTail {d s g h b} (μ : Maps d s (b :: g) h) :
    Maps d (s ∘ Nat.succ) g h := by
  intro i a e
  have j := μ (i+1) a (by simpa using e)
  rw [tailLift] at j
  exact j

/-- Dependent domains are reindexed too. -/
theorem Maps.restrict {d s g h} (μ : Maps d s g h) (w : Formed d g) (m : Nat) :
    Maps d (gather (dependencies g m) s) (shrinkCtx g m).1 h := by
  induction w generalizing s m with
  | nil => intro i b e; change ([] : Ctx)[i]? = some _ at e; simp at e
  | @cons g l b _ ty ih =>
    simp only [dependencies_cons,shrinkCtx_cons]
    split
    · let n := m >>> 1 ||| footprint b.ty
      let r := gather (0 :: (dependencies g n).map Nat.succ) s
      have tail : r ∘ Nat.succ = gather (dependencies g n) (s ∘ Nat.succ) :=
        skipIndex _ _
      change Maps d r (onBinder (shrinkCtx g n).2 b :: (shrinkCtx g n).1) h
      intro i a e
      cases i with
      | zero =>
        simp at e
        subst a
        have j := μ 0 b rfl
        rw [unlift] at j
        rw [unlift,tail]
        simp only [onBinder]
        rw [ty.factor (s ∘ Nat.succ) (m := n) (fun i bit => by simp [n,Nat.testBit_or,bit])]
        exact j
      | succ i =>
        rw [tailLift]
        have j := ih (mapsTail μ) n i a (by simpa using e)
        rw [← tail] at j
        exact j
    · rw [skipIndex]
      exact ih (mapsTail μ) _
end Yuta.Typing

namespace Yuta.Admission
open Yuta.Typing Yuta.Term Yuta.Metatheory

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
  refine ⟨μ.typed.restrict w m,μ.formed,?_,?_⟩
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
