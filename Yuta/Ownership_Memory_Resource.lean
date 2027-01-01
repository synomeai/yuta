import Yuta.Ownership_Memory_Paid
namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Typing
open Yuta.Admission

variable {d : Column}

mutual
theorem Paid.tracks {g t r u} (p : Paid d g t r u) : Mask u r.reads := by
  match p with
  | .var (i := i) _ =>
    intro j
    change Tracks ((if i == j then (1 : YutaUsage.D) else 0).get 1) (j == i)
    by_cases z : i = j
    · subst j; simp; exact ⟨(fun e => by cases e),fun _ => rfl⟩
    · rw [show (j == i) = false by simp [Ne.symm z]]; simp [z]; exact ⟨fun _ => rfl,fun e => by cases e⟩
  | .imm _ => exact fun _ => ⟨fun _ => rfl,fun e => by cases e⟩
  | .lam body _ _ => exact fun i => Paid.tracks body (i+1)
  | .app _ _ l r => exact fun i => (Paid.tracks l i).add (PaidArgs.tracks r i)
  | .pack _ xs | .intro _ _ xs => exact PaidArgs.tracks xs
  | .split _ _ l r _ _ => exact fun i => (Paid.tracks l i).add (Paid.tracks r (i+2))
  | .elim _ _ _ sub arms bill =>
    exact fun i => (Paid.tracks sub i).add ((PaidArms.branchMask arms).bill bill i)
termination_by structural p

theorem PaidArgs.tracks {g ms ts rs u} (p : PaidArgs d g ms ts rs u) : Mask u rs.reads := by
  match p with
  | .nil => exact fun _ => ⟨fun _ => rfl,fun e => by cases e⟩
  | .skip (b := b) (u := u) off rest =>
    intro i
    have z := weightMask b ((u i).get 1) false (by simp [off])
    rw [off] at z
    exact z.add (PaidArgs.tracks rest i)
  | .keep (b := b) (u := u) on head rest =>
    intro i
    have z := weightMask b ((u i).get 1) _ (fun _ => Paid.tracks head i)
    rw [on,Bool.true_and] at z
    exact z.add (PaidArgs.tracks rest i)
termination_by structural p

theorem PaidArms.branchMask {g n k cs armsT ps} (p : PaidArms d g n k cs armsT ps) :
    BranchMask ps armsT.reads := by
  match p with
  | .empty => simp [BranchMask,Methods.reads]
  | .cons _ head rest => exact BranchMask.cons (Paid.tracks head) (PaidArms.branchMask rest)
termination_by structural p
end

theorem PaidArms.tracks {g u n k cs armsT ps}
    (p : PaidArms d g n k cs armsT ps) (bill : Bill ps u) : Mask u armsT.reads :=
  p.branchMask.bill bill

theorem erases {d : Column} (closed : d.slots = []) {g t u} (h : Spends d g t u) :
    ∃ e, Erase d g t e ∧ Mask u e.uses := by
  obtain ⟨r,p⟩ := erasePaid closed h
  exact ⟨r.lower,p.tree.lower,by rw [Tree.use]; exact p.tracks⟩

theorem compiled {D : Fams} {is : List Yuta.Admission.Item} {t a u} (T : Yuta.Admission.Table D)
    (b : Built D is) (w : Whole is) (ok : TermOK D (scope is) t a u) :
    ∃ p, Compiles D.sig ((scope is).at_ t) p := by
  obtain ⟨_,s,_⟩ := (b.safe T ok .refl).2.2
  rw [wholeCtx w] at s
  obtain ⟨e,h,_⟩ := erases (by simp [flat,T.closed]) s
  exact ⟨_,e,h,rfl⟩

end Yuta.Memory
