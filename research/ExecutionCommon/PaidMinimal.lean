import ContextLease

/-! A support minimum for fixed source and erased tree. This proof uses
the tree as a specification. BillMinimal studies the actual checker. -/
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena
namespace Arena.PaidMinimal
open YutaUsage (Grade Rig)
variable {d : Param.Column} {g : Ctx} {t : Expr} {z : Tree} {u : Uses}
def cut (m : Nat → Bool) (v : Uses) : Uses := fun j =>
  if m j then v j else YutaUsage.pair ((v j).get 0) 0 (Nat.zero_le _)
theorem lin (m) : Linear (cut m) where
  empty := by
    funext j; apply Grade.ext; intro c; cases m' : m j <;> simp only [cut,m'] <;> match c with | 0 | 1 => rfl
  add := by
    intro x y; funext j; apply Grade.ext; intro c
    cases m' : m j <;> simp only [plus,cut,m'] <;> match c with | 0 | 1 => rfl
  scale := by
    intro k x; funext j; apply Grade.ext; intro c
    cases m' : m j
    · simp only [times,cut,m']
      match c with
      | 0 => rfl
      | 1 => exact ((Rig.mc (k.get 1) 0).trans (Rig.zm _)).symm
    · simp [times,cut,m']
  arms := by
    intro J ms b k fair i c
    cases h : m i
    · simp only [cut,h]
      match c with
      | 0 => exact fair i 0
      | 1 => exact Fair.zero
    · simpa [cut,h] using fair i c

def up (m : Nat → Bool) : Nat → Bool := fun j => Nat.casesOn j true m
def Keeps (l m : Nat → Bool) := ∀ i, l i = true → m i = true
theorem restrict (p : Yuta.Memory.Paid d g t z u) :
    ∀ m, Keeps z.reads m → Yuta.Memory.Paid d g t z (cut m u) := by
  induction p using Yuta.Memory.Paid.rec
    (motive_2 := fun g ms xs es v _ => ∀ m, Keeps es.reads m → PaidArgs d g ms xs es (cut m v))
    (motive_3 := fun g n k cs es ps _ => ∀ m, Keeps es.reads m → PaidArms d g n k cs es (through (cut m) ps)) with
  | @var g i b found =>
    intro m h
    have eq : cut m (delta i) = delta i := by
      funext j
      by_cases e : i = j
      · subst j; simp [cut,h i (by simp [Tree.reads])]
      · simp [delta,e,cut]
        intro _
        apply Grade.ext; intro c; match c with | 0 | 1 => rfl
    rw [eq]; exact .var found
  | imm x => intro m h; rw [(lin m).empty]; exact .imm x
  | @lam _ _ _ _ _ v _ _ fit cap ih =>
    intro m h
    have a := ih (up m) (fun i r => by cases i with
      | zero => rfl
      | succ j => exact h j r)
    refine .lam a fit ?_
    intro k i b e
    rcases cap k i b e with q|q
    · exact .inl q
    · right; change (cut m (tail v) i).get 0 = 0
      unfold cut; split <;> exact q
  | app ty join _ _ l r =>
    intro m h
    rw [(lin m).add]
    exact .app ty join (l m (fun i a => h i (Bool.or_eq_true_iff.mpr (.inl a))))
      (r m (fun i a => h i (Bool.or_eq_true_iff.mpr (.inr a))))
  | pack join _ ih => intro m h; exact .pack join (ih m h)
  | intro x y _ ih => intro m h; exact .intro x y (ih m h)
  | split ty join _ _ x y l r =>
    intro m h
    rw [(lin m).add]
    have a := r (up (up m)) (fun i w => by
      match i with
      | 0 | 1 => rfl
      | j+2 => exact h j (Bool.or_eq_true_iff.mpr (.inr w)))
    exact .split ty join (l m (fun i w => h i (Bool.or_eq_true_iff.mpr (.inl w)))) a x y
  | elim x y w _ _ bill l r =>
    intro m h
    rw [(lin m).add]
    exact .elim x y w (l m (fun i a => h i (Bool.or_eq_true_iff.mpr (.inl a))))
      (r m (fun i a => h i (Bool.or_eq_true_iff.mpr (.inr a)))) ((lin m).bill bill)
  | nil => rename_i m h; rw [(lin m).empty]; exact .nil
  | skip off _ ih => rename_i m h; rw [(lin m).add,(lin m).scale]; exact .skip off (ih m h)
  | keep on _ _ l r =>
    rename_i m h
    rw [(lin m).add,(lin m).scale]
    exact .keep on (l m (fun i a => h i (Bool.or_eq_true_iff.mpr (.inl a))))
      (r m (fun i a => h i (Bool.or_eq_true_iff.mpr (.inr a))))
  | empty => rename_i m h; exact .empty
  | cons x _ _ l r =>
    rename_i m h
    exact .cons x (l m (fun i a => h i (Bool.or_eq_true_iff.mpr (.inl a))))
      (r m (fun i a => h i (Bool.or_eq_true_iff.mpr (.inr a))))

theorem minimal (p : Yuta.Memory.Paid d g t z u) :
    ∃ v, Yuta.Memory.Paid d g t z v ∧ Within v u ∧
      (∀ i, (v i).get 0 = (u i).get 0) ∧
      ∀ i, ((v i).get 1 ≠ 0 ↔ z.reads i = true) ∧
        (z.reads i = true ↔ ∀ w, Yuta.Memory.Paid d g t z w → (w i).get 1 ≠ 0) := by
  have q := restrict p z.reads (fun _ => id)
  have force : ∀ i, z.reads i = true → ∀ w, Yuta.Memory.Paid d g t z w → (w i).get 1 ≠ 0 :=
    fun i r _ k h => Bool.noConfusion (r.symm.trans ((k.tracks i).1 h))
  refine ⟨_,q,?_,?_,?_⟩
  · intro i c
    unfold cut
    split
    · exact Usage.self u i c
    · rename_i h
      match c with
      | 0 => exact Usage.self u i 0
      | 1 =>
        refine ⟨Nat.zero_le _,fun le => ?_⟩
        change (0 : YutaUsage.Q) = _
        cases e : (u i).get 1 with
        | none => rfl
        | once => exact (h ((p.tracks i).2 e)).elim
        | many => rw [e] at le; contradiction
  · intro i; unfold cut; split <;> rfl
  · intro i
    have back : (cut z.reads u i).get 1 ≠ 0 → z.reads i = true := by
      intro h
      apply Classical.byContradiction; intro e
      unfold cut at h
      rw [ite_eq_right e] at h
      exact h rfl
    exact ⟨⟨back,fun r => force i r _ q⟩,force i,fun h => back (h _ q)⟩
#print axioms minimal
theorem physical {sig : Param.Sig} {b : Book} {σ : Sub} {r : Rho}
    {c : Config} {s : Pop.Store} {rest : Stack} {f : Nat → List Nat}
    (p : Yuta.Memory.Paid (Param.flat sig) g t z u)
    (st : Stock sig b g σ r u z.reads)
    (hi : Usage.Upper (Param.frame sig g) u)
    (empty : ∀ i, shareAt sig b.ty i → f i = [])
    (layout : c.stack = Lifetime.inputs z.reads r ++ rest) (ok : Live.Sound c s) :
    ∃ v, Yuta.Memory.Paid (Param.flat sig) g t z v ∧ Within v u ∧
      Stock sig b g σ r v z.reads ∧
      Conserve.due f u r = Conserve.due f v r ∧
      Conserve.residual u r = Conserve.residual v r ∧
      ∀ ids : List Nat, Live.Sound c (ids.foldl Live.release s) ↔
        ∀ i ∈ ids, ¬ ContextLease.Needs (ContextLease.View c.history b σ r i) v ∧
          ¬ Flow.ReadsAt c.history rest i := by
  obtain ⟨v,q,le,_,supp⟩ := minimal p
  have sv : Stock sig b g σ r v z.reads := by
    refine ⟨st.size,?_⟩
    intro i read
    obtain ⟨x,y,a,e,h,k,j,n,m⟩ := st.read i read
    refine ⟨x,y,a,e,h,k,j,n,fun lin => ?_⟩
    exact ((le i 1).2 (by rw [m lin]; decide)).trans (m lin)
  obtain ⟨eq,res,_⟩ := PaidRights.exactDebit q le hi sv empty
  refine ⟨v,q,le,sv,eq,res,?_⟩
  intro ids
  have access (i : Nat) : Flow.ReadsAt c.history (Lifetime.inputs z.reads r) i ↔
      ContextLease.Needs (ContextLease.View c.history b σ r i) v := by
    rw [Lifetime.roots st]
    exact ⟨fun ⟨j,h,w⟩ => ⟨j,(supp j).1.mpr h,w⟩,
      fun ⟨j,h,w⟩ => ⟨j,(supp j).1.mp h,w⟩⟩
  simp only [Lifetime.cutIff layout ok,access]
#print axioms physical
end Arena.PaidMinimal
