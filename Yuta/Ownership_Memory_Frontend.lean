import Yuta.Ownership_Memory_Choose
import Yuta.Ownership_Memory_Connect

namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Admission

theorem proveTask {D : Fams} {T : Expr} (tab : Tabled D) (deep : Under D T) : Task D T := by
  rintro g e tree u σ b r rfl paid maps st ok ck
  cases paid with
  | var =>
    rw [runVar]
    exact evalVar ok st
  | imm h =>
    apply evalImm ok
    cases h <;> simp only [runUniv,runPi,runSigma,runFam] <;> constructor
  | lam p fit cap =>
    rw [Yuta.Typing.flatAct] at p
    exact evalLambda tab p fit cap maps st ok ck
  | app j view fn args =>
    rw [Yuta.Typing.flatAct] at j
    exact evalCall tab deep.small j view fn args maps st ok ck
  | pack view args =>
    rw [Yuta.Typing.flatAct] at view
    exact evalPack tab deep.small view args maps st ok ck
  | split j view sub body l h =>
    rw [Yuta.Typing.flatAct] at j
    exact evalSplit tab deep.small j view sub body l h maps st ok ck
  | intro found tag args => exact evalIntro tab deep.small found tag args maps st ok ck
  | elim found _ _ sub methods bill =>
    rw [runElim] at deep ck ⊢
    rename_i k f x z ux ps v m p bs arms _ _
    have flip := Stock.flip (f := z.reads) (l := arms.reads) st
    have mask := methods.tracks bill
    have cap := flip.first mask
    obtain ⟨c,y,w,e,s,h,point,ev⟩ := deep.small _ (.single (.inr .elimX)) rfl sub maps
      (flip.second mask sub.tracks) ok ck.elim
    have step := h.map (.elim k p (Yuta.Metatheory.run σ m) (bs.map (Yuta.Metatheory.run σ)) ·)
      (fun q => .elim (.same _) (.same _) q)
    obtain ⟨d,l,out,a,good,red,pt,sel⟩ :=
      proveSelect tab (deep.star step) rfl ⟨f,bs,ps,maps,found,methods,bill,rfl⟩
        (cap.ext e) point s (ck.star tab step)
    refine ⟨d,l,out,e.trans a,good,step.trans red,pt,?_⟩
    intro names ty eq
    have same : (Tree.dispatch k z arms).reads = fun i => arms.reads i || z.reads i :=
      by funext i; rw [Tree.reads,Bool.or_comm]
    rw [same,burn_or]
    exact .dispatch cap.capture (ev _ _ (a.prev eq)) (sel _ _ eq)

-- A recursive elimination is an argument in the application produced by
-- the iota step. Prove selection together with evaluation at each smaller term.
theorem fullEval {D : Fams} {T : Expr} (tab : Tabled D) (sn : SN T) : Full D T := by
  suffices ∀ t, Acc Below t → Full D t ∧ Under D t from (this T sn.below).1
  intro t a
  induction a with
  | intro t _ ih =>
    have recur : Under D t := by
      intro u h
      cases h with
      | single h => exact (ih _ h).1
      | tail p h => exact (ih _ h).2 _ p
    exact ⟨⟨proveTask tab recur,proveSelect tab recur⟩,recur⟩

theorem Paid.scoped {d g t tree u} (p : Paid d g t tree u) :
    ∀ i, g.length ≤ i → tree.reads i = false := by
  induction p using Paid.rec
    (motive_2 := fun g _ _ es _ _ => ∀ i, g.length ≤ i → es.reads i = false)
    (motive_3 := fun g _ _ _ arms _ _ => ∀ i, g.length ≤ i → arms.reads i = false) with
  | var get =>
    intro i le
    have := (List.getElem?_eq_some_iff.mp get).choose
    rw [Tree.reads,beq_eq_false_iff_ne]; omega
  | imm | nil | empty => intros; rfl
  | lam _ _ _ ih => exact fun i le => ih (i+1) (by simpa using le)
  | app _ _ _ _ l r | elim _ _ _ _ _ _ l r =>
    intro i le; simp [Tree.reads,l i le,r i le]
  | pack _ _ ih | intro _ _ _ ih => exact ih
  | skip _ _ ih i le => exact ih i le
  | split _ _ _ _ _ _ l r =>
    intro i le; simp [Tree.reads,l i le,r (i+2) (by simpa using le)]
  | keep _ _ _ l r i le => simp [Trees.reads,l i le,r i le]
  | cons _ _ _ l r i le => simp [Methods.reads,l i le,r i le]

theorem acceptedEval : FrontEnd := by
  intro D is t a u tab built full ok
  obtain ⟨j,sh,_,sp,_⟩ := built.safe tab.table.2 ok .refl
  rw [wholeCtx full] at j sh sp
  obtain ⟨tree,paid⟩ := erasePaid (by simp [Yuta.Typing.flat,tab.table.2.closed]) sp
  have sn := tab.table.2.ready.strong (built.stands tab.table.2).formed ok.typed
  let b : Book := ⟨[],Expr.var,Expr.var⟩
  have task : Task D ((scope is).at_ t) := (fullEval tab sn).1
  obtain ⟨c,v,w,_,sound,red,pt,ev⟩ :=
    task (σ := Expr.var) (b := b) (r := []) (by simp [idRun]) paid
      (by intro i x h; simp at h)
      ⟨rfl,fun i hit => by rw [paid.scoped i (Nat.zero_le _)] at hit; contradiction⟩
      (by simp [SoundBook,b]) ⟨⟨_,j⟩,sh⟩
  exact ⟨tree,c.objs,v,c.terms,c.ty,w,paid.tree,ev _ _ (.refl _),sound.typed,pt.1,red⟩

theorem checkedAll {D : Fams} {is : List Item} {t a u}
    (tab : Tabled D) (built : Built D is) (full : Whole is) (ok : TermOK D (scope is) t a u) :
    ∃ p, Compiles D.sig ((scope is).at_ t) p ∧ Guarantees D.sig ((scope is).at_ t) p :=
  combine acceptedEval evalTrace tab built full ok

theorem checkedTrace {D : Fams} {is : List Item} {t a u p}
    (tab : Tabled D) (built : Built D is) (full : Whole is) (ok : TermOK D (scope is) t a u)
    (gen : Compiles D.sig ((scope is).at_ t) p) :
    ∃ hist v, Model.Finishes p hist v := by
  obtain ⟨r,_,v,_,_,_,er,ev,_⟩ := acceptedEval tab built full ok
  rw [compiled_unique tab.table.2.ready.tidy gen ⟨r.lower,er.lower,rfl⟩]
  obtain ⟨hist,fin,_⟩ := evalTrace ev
  exact ⟨hist,v,fin⟩

end Yuta.Memory
