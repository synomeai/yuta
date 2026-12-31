import research.Memory.Paid
namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Typing
open YutaUsage (Q rank Fits)

variable {d : Column} {g : Ctx} {t : Expr} {r : Tree} {u v : Uses}
  {ms : List YutaUsage.Grant} {ts : List Expr} {rs : Trees}

theorem Paid.tracks (p : Paid d g t r u) : Mask u r.reads := by
  induction p using Paid.rec
    (motive_2 := fun _ _ _ es v _ => Mask v es.reads)
    (motive_3 := fun _ _ _ _ arms ps _ => BranchMask ps arms.lower) with
  | @var g i b found =>
    intro j
    change Tracks ((if i == j then (1 : YutaUsage.D) else 0).get 1) (j == i)
    by_cases z : i = j
    · subst j; simp; exact ⟨(fun e => by cases e),fun _ => rfl⟩
    · rw [show (j == i) = false by simp [Ne.symm z]]; simp [z]; exact ⟨fun _ => rfl,fun e => by cases e⟩
  | imm => exact fun _ => ⟨fun _ => rfl,fun e => by cases e⟩
  | lam _ _ _ ih => exact fun i => ih (i+1)
  | app _ _ _ _ l r => exact fun i => (l i).add (r i)
  | pack _ _ ih | intro _ _ _ ih => exact ih
  | split _ _ _ _ _ _ l r => exact fun i => (l i).add (r (i+2))
  | elim _ _ _ _ _ bill l r =>
    have z := r.bill bill
    unfold anyArm at z
    rw [Methods.use] at z
    exact fun i => (l i).add (z i)
  | nil => exact fun _ => ⟨fun _ => rfl,fun e => by cases e⟩
  | @skip _ _ _ _ _ b _ u off _ ih =>
    intro i
    have z := weightMask b ((u i).get 1) false (by simp [off])
    rw [off] at z
    exact z.add (ih i)
  | @keep _ _ _ u _ _ _ _ b on _ _ l r =>
    intro i
    have z := weightMask b ((u i).get 1) _ (fun _ => l i)
    rw [on,Bool.true_and] at z
    exact z.add (r i)
  | empty => simp [BranchMask,anyArm,Methods.lower]
  | cons _ _ _ x y =>
    rw [Methods.lower]
    apply BranchMask.cons _ y
    simpa [Tree.use] using x

theorem PaidArgs.tracks (p : PaidArgs d g ms ts rs u) : Mask u rs.reads := by
  induction p using PaidArgs.rec (motive_1 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ => True) with
  | nil => exact fun _ => ⟨fun _ => rfl,fun e => by cases e⟩
  | @skip _ _ _ _ _ b _ u off _ ih =>
    intro i
    have z := weightMask b ((u i).get 1) false (by simp [off])
    rw [off] at z
    exact z.add (ih i)
  | @keep _ _ _ u _ _ _ _ b on p _ _ r =>
    intro i
    have z := weightMask b ((u i).get 1) _ (fun _ => p.tracks i)
    rw [on,Bool.true_and] at z
    exact z.add (r i)
  | _ => trivial

theorem PaidArms.tracks {n k cs armsT ps}
    (p : PaidArms d g n k cs armsT ps) (bill : Bill ps u) : Mask u armsT.reads := by
  suffices BranchMask ps armsT.lower by
    have z := this.bill bill
    unfold anyArm at z
    rwa [Methods.use] at z
  clear bill
  induction p using PaidArms.rec (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ => True) with
  | empty => simp [BranchMask,anyArm,Methods.lower]
  | cons _ q _ _ y =>
    rw [Methods.lower]
    apply BranchMask.cons _ y
    simpa [Tree.use] using q.tracks
  | _ => trivial

end Yuta.Memory
