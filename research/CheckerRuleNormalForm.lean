import research.CheckerRuleClosedEvaluation

namespace UK3
open UK2 Compute

theorem resolvedNormal {t} (f : UK2.normal true t = true) (cl : ∀ ds, expand ds t = t) :
    normal false t = true := by
  induction t using Expr.rec
    (motive_2 := fun xs => (xs.map (UK2.normal true)).all id = true →
      (∀ ds, xs.map (expand ds) = xs) → (xs.map (normal false)).all id = true) with
  | global k => have := cl [(k,.univ 0)]; simp [expand] at this
  | nil => rfl
  | var | univ => simp [normal]
  | cons =>
    simp only [List.map_cons,List.cons.injEq,forall_and,List.all_cons,id_eq,
      Bool.and_eq_true] at *
    grind
  | _ =>
    simp only [normal,Bool.and_eq_true,expand,Expr.pi.injEq,Expr.lam.injEq,
      Expr.sigma.injEq,Expr.app.injEq,Expr.pack.injEq,Expr.split.injEq,Expr.fam.injEq,
      Expr.intro.injEq,Expr.elim.injEq,forall_and,true_and] at *
    grind

theorem completeForm {n t u} (h : computeAt n t = .ok u) (cl : ∀ ds, expand ds u = u) :
    normal false u = true := resolvedNormal (correct h).2 cl

theorem checkedNormal {d q t u n} (h : Request.check q d t = .ok ())
    (e : computeAt n (expanded d t) = .ok u) : normal false u = true :=
  completeForm e (Delta.noGlobals (Delta.expandedNorm h e) rfl)

#print axioms checkedNormal
end UK3
