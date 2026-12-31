import WalkWith

-- Regression against the independent checker in the reference checkout.
namespace OneContext.WalkWith
open UK2 UK3 Param
open M1.Total (Each)
variable {D : Fams} {S : Scope}
private theorem forgetApp (ok : Ready D.sig) (n : Known D S) {f x}
    (no : IsLambda f = false) (a : Checked false D S f) (b : Checked false D S x) :
    (applyW ok n no a b).forget = appW ok n.formed no a.forget b.forget := by
  cases a <;> cases b <;> first | rfl | rw [applyW,forgetAttach]; rfl

private theorem forgetList (ok : Ready D.sig) (n : Known D S) (xs : List Expr)
    (ih : ∀ x ∈ xs, (project false ok n x).forget = OneContext.walk ok n x) :
    gather (Each.build xs fun x _ => OneContext.walk ok n x) =
      (collect xs (fun x _ => project false ok n x)).forget := by
  rw [← gather_eq]
  congr 2
  funext x h
  exact (ih x h).symm

-- Induct on the original checker, including its failure branches.
set_option maxHeartbeats 3000000 in
theorem forgetCheck (ok : Ready D.sig) (n : Known D S) (t : Expr) :
    (project false ok n t).forget = OneContext.walk ok n t := by
  fun_induction OneContext.walk ok n t
  all_goals rw [project_step]; simp only [rule,regular,batch_pure]
  all_goals first | rfl | try simp only [forgetAttach, *]
  all_goals first | rfl | exact forgetAttach _ _ | skip
  all_goals try erw [forgetApp]; simp only [*]
  case case29 => rename_i ih; rw [forgetList _ _ _ ih]
  case' case30 => rename_i ih; rw [forgetList _ _ _ ih]
  -- Expose the matching child results before splitting the emitting cases.
  case' case31 => rename_i ih1 ih2; rw [forgetList _ _ _ ih1, ← ih2]; clear ih2
  case' case9 => rename_i ih; rw [← ih]; clear ih
  case' case25 => rename_i ih2 ih1; rw [← ih2, ← ih1]; clear ih1 ih2
  case' case13 => rename_i ih; rw [← ih]; clear ih
  case' case28 => rename_i ih; rw [← ih]; clear ih
  all_goals split <;> simp_all only [forgetYes,forgetNo,Batch.forget,Walk.yes.injEq,reduceCtorEq]
  all_goals subst_vars
  all_goals try simp only [*]
  all_goals first | rfl | exact forgetAttach _ _ | skip
  all_goals try split <;> simp only [forgetYes,forgetNo, *]
  all_goals first | rfl | exact forgetAttach _ _ | skip
  all_goals first | unfold packW | unfold elimW | unfold splitW
  all_goals split <;> first | rfl | contradiction

theorem forgetWalk (ok : Ready D.sig) (n : Known D S) (t : Expr) :
    (walkBoth ok n t).forget = OneContext.walk ok n t :=
  (project_eq true ok n t).trans (forgetCheck ok n t)

end OneContext.WalkWith
