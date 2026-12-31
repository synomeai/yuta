import Yuta.Kernel.Expansion
import Yuta.Kernel.ComputeSoundness

namespace Yuta.Metatheory
open Yuta.Term

/-- Recover the source argument of a parallel reduct at the same position. -/
theorem Pars.source {xs ys} (p : Pars xs ys) {j : Nat} {y} (h : ys[j]? = some y) :
    ∃ x, xs[j]? = some x ∧ Par x y := by
  have lt : j < xs.length := by rw [p.size]; exact (List.getElem?_eq_some_iff.mp h).choose
  exact ⟨_,List.getElem?_eq_getElem lt,p.get (List.getElem?_eq_getElem lt) h⟩

/-- A settled term is a closed normal form with respect to global names
exactly when no choice of definitions can change it. Local indices are allowed. -/
theorem normal_iff_settled (t : Expr) :
    normal t = true ↔ Compute.settled t = true ∧ ∀ ds, expand ds t = t := by
  induction t using Expr.rec
    (motive_2 := fun xs => (xs.map normal).all id = true ↔
      (xs.map Compute.settled).all id = true ∧ ∀ ds, xs.map (expand ds) = xs) with
  | global k =>
    constructor
    · simp [normal]
    · rintro ⟨_,h⟩; have := h [(k,.univ 0)]; simp [expand] at this
  | _ =>
    simp only [normal,Compute.settled,expand,List.map_nil,List.map_cons,List.all_nil,
      List.all_cons,id_eq,Bool.and_eq_true,List.cons.injEq,Expr.pi.injEq,Expr.lam.injEq,
      Expr.sigma.injEq,Expr.app.injEq,Expr.pack.injEq,Expr.split.injEq,Expr.fam.injEq,
      Expr.intro.injEq,Expr.elim.injEq,forall_and,true_and] at *
    grind

theorem Par.stable {t u} (p : Par t u) (n : normal t = true) : t = u :=
  Compute.stable p ((normal_iff_settled t).mp n).1

theorem Star.stable {t u} (p : Star t u) (n : normal t = true) : t = u :=
  Compute.starSettled p ((normal_iff_settled t).mp n).1

theorem Join.unique {a b} (p : Join a b) (l : normal a = true) (r : normal b = true) : a = b :=
  Compute.unique p ((normal_iff_settled a).mp l).1 ((normal_iff_settled b).mp r).1

/-- A certificate about the source itself. It can be produced by any
    reduction strategy and is independent of the checker and its limits. -/
structure NormalForm (source : Expr) where
  term : Expr
  reached : Star source term
  stable : normal term = true

theorem NormalForm.unique {t} (x y : NormalForm t) : x.term = y.term :=
  (confluence x.reached y.reached).unique x.stable y.stable

end Yuta.Metatheory

namespace Yuta.Term
open Yuta.Metatheory

theorem headStable (t : Expr) (h : normal t = true) : step t = none :=
  Compute.headSettled t ((normal_iff_settled t).mp h).1

#print axioms headStable

-- A fragment with arbitrary constructor depth and beta redexes. No
-- typing premise or post-check is needed for termination in this fragment.
inductive Chain : Expr → Prop where
  | base (k j) : Chain (.intro k j [])
  | link (k j) {x} : Chain x → Chain (.intro k j [x])
  | identity (k : String) {x} : Chain x → Chain (.app (.lam .once lin (.fam k []) (.var 0)) x)

theorem chainNormal {t} (h : Chain t) :
    ∃ u, normal u = true ∧ Yuta.Metatheory.Star t u := by
  induction h with
  | base k j => exact ⟨_,by simp [normal],.refl⟩
  | link k j _ ih =>
    obtain ⟨u,n,p⟩ := ih
    exact ⟨.intro k j [u],by simp [normal,n],p.map (fun x => .intro k j [x])
      (fun e => .intro (.cons e .nil))⟩
  | identity k _ ih =>
    obtain ⟨u,n,p⟩ := ih
    refine ⟨u,n,.cons (.beta (.same _) (.same _)) ?_⟩
    simpa [subst,mapVars,Yuta.Metatheory.lift_zero] using p
end Yuta.Term
#print axioms Yuta.Term.chainNormal
