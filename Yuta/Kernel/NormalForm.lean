import Yuta.Kernel.Expansion
import Yuta.Kernel.ComputeSoundness

namespace Yuta.Metatheory
open Yuta.Term

-- A route in the target list was already present in the source.
theorem Pars.source {xs ys} (p : Pars xs ys) {j : Nat} {y} (h : ys[j]? = some y) :
    ∃ x, xs[j]? = some x := by
  have lt := (List.getElem?_eq_some_iff.mp h).choose
  rw [← p.size] at lt
  exact ⟨_,List.getElem?_eq_getElem lt⟩

theorem Par.stable {t u} (p : Par t u) (n : normal t = true) : t = u := by
  induction p using Par.rec (motive_2 := fun xs ys _ => (xs.map normal).all id = true → xs = ys) with
  | iota _ bs xs arm path len _ _ _ =>
    obtain ⟨_,e⟩ := bs.source arm
    have h := headStable _ n
    rw [dispatch e path (len.trans xs.size.symm)] at h
    contradiction
  | beta | pair => have h := headStable _ n; contradiction
  | univ | var | global | nil => rfl
  | cons _ _ l r =>
    rename_i k
    simp only [List.map_cons,List.all_cons,id_eq,Bool.and_eq_true] at k
    rw [l k.1,r k.2]
  | pi _ _ l r | lam _ _ l r | sigma _ _ l r =>
    simp only [normal,Bool.and_eq_true] at n
    rw [l n.1,r n.2]
  | app _ _ l r =>
    simp only [normal,Bool.and_eq_true] at n
    rw [l n.1.2,r n.2]
  | pack _ _ _ l r s =>
    simp only [normal,Bool.and_eq_true] at n
    rw [l n.1.1,r n.1.2,s n.2]
  | split _ _ _ l r s | elim _ _ _ l r s =>
    simp only [normal,Bool.and_eq_true] at n
    rw [l n.1.1.2,r n.1.2,s n.2]
  | intro _ l | fam _ l => rw [l (by simpa only [normal] using n)]

theorem Star.stable {t u} (p : Star t u) (n : normal t = true) : t = u := by
  induction p with
  | refl => rfl
  | cons l _ ih => cases l.stable n; exact ih n

theorem Join.unique {a b} (p : Join a b) (l : normal a = true) (r : normal b = true) : a = b := by
  obtain ⟨_,u,v⟩ := p
  exact (u.stable l).trans (v.stable r).symm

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
open Expr

#print axioms headStable
end Yuta.Term

namespace Yuta.Term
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
