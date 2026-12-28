import Yuta.Kernel.UK2.Expansion
import Yuta.Kernel.UK3.Compute

namespace UK3
open UK2

/-- A certificate about the source itself. It can be produced by any
    reduction strategy and is independent of the checker and its limits. -/
structure NormalForm (source : Expr) where
  term : Expr
  reached : Star source term
  stable : normal false term = true

theorem NormalForm.unique {t} (x y : NormalForm t) : x.term = y.term :=
  (confluence x.reached y.reached).unique x.stable y.stable

end UK3

namespace UK2
open Expr

#print axioms headStable
end UK2

namespace UK2
-- A fragment with arbitrary constructor depth and beta redexes. No
-- typing premise or post-check is needed for termination in this fragment.
inductive Chain : Expr → Prop where
  | base (k j) : Chain (.intro k j [])
  | link (k j) {x} : Chain x → Chain (.intro k j [x])
  | identity (k : String) {x} : Chain x → Chain (.app (.lam .once lin (.fam k []) (.var 0)) x)

theorem chainNormal {t} (h : Chain t) :
    ∃ u, normal false u = true ∧ UK3.Star t u := by
  induction h with
  | base k j => exact ⟨_,by simp [normal],.refl⟩
  | link k j _ ih =>
    obtain ⟨u,n,p⟩ := ih
    exact ⟨.intro k j [u],by simp [normal,n],p.map (fun x => .intro k j [x])
      (fun e => .intro (.cons e .nil))⟩
  | identity k _ ih =>
    obtain ⟨u,n,p⟩ := ih
    refine ⟨u,n,.cons (.beta (.same _) (.same _)) ?_⟩
    simpa [subst,mapVars,UK3.lift_zero] using p
end UK2
#print axioms UK2.chainNormal
