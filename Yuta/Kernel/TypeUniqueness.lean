import Yuta.Kernel.FamilySubjectReduction

namespace Yuta.Metatheory
open Yuta.Term

theorem Join.levels {i j} (h : Join (.univ i) (.univ j)) : i = j := by
  have e := h.unique (by simp [normal]) (by simp [normal])
  exact Expr.univ.inj e

end Yuta.Metatheory

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr

theorem typeUnique {d g t a b} (j : Types d g t a) (k : Types d g t b) : Join a b := by
  induction j using Types.induct (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ _ _ _ => True) generalizing b with
  | conv _ v ih => exact v.symm.trans (ih k)
  | var h | global h =>
    obtain ⟨_,o,p⟩ := k.origin
    cases o; rename_i e; cases h.symm.trans e; exact p
  | univ | pack | split | fam =>
    obtain ⟨_,o,p⟩ := k.origin
    cases o; exact p
  | pi _ _ l r | sigma _ _ l r =>
    obtain ⟨_,o,p⟩ := k.origin
    cases o; rename_i x y
    cases Join.levels (l x)
    cases Join.levels (r y)
    exact p
  | lam _ _ _ ih =>
    obtain ⟨_,o,p⟩ := k.origin
    cases o with
    | lam _ y => exact ((ih y).map (fun t => .pi _ _ _ t) (fun h => .pi (.same _) h)).trans p
  | app _ v _ ih _ =>
    obtain ⟨_,o,p⟩ := k.origin
    cases o with
    | app l r _ => exact ((v.symm.trans ((ih l).trans r)).pi.2.2.2.plugBoth _).trans p
  | intro f tag _ _ =>
    obtain ⟨_,o,p⟩ := k.origin
    cases o with
    | intro e h _ => cases f.symm.trans e; cases tag.symm.trans h; exact p
  | elim _ _ _ _ v _ _ _ _ ih =>
    obtain ⟨_,o,p⟩ := k.origin
    cases o with
    | elim _ _ _ x r =>
      exact (Meet.apps ((Meet.of (v.symm.trans ((ih x).trans r))).2.append (.refl _)) _).trans p
  | _ => trivial

variable {d : Sig} {g : Ctx} {f x a : Expr}

/-- Invert an application, retaining conversion of the result type. -/
theorem Types.ofApp (j : Types d g (.app f x) a) :
    ∃ k b A B, Types d g f (.pi k b A B) ∧ Types d g x A ∧ Join (Yuta.Term.subst [x] B) a := by
  obtain ⟨_,o,out⟩ := j.origin
  cases o with
  | app fn v args =>
    cases args with | cons arg _ => exact ⟨_,_,_,_,fn.conv v,by simpa using arg,out⟩

theorem Types.appliedAt {k b A B} (fn : Types d g f (.pi k b A B))
    (app : Types d g (.app f x) a) : Types d g x A ∧ Join (Yuta.Term.subst [x] B) a := by
  obtain ⟨_,_,_,_,jf,jx,out⟩ := app.ofApp
  obtain ⟨_,_,dom,cod⟩ := (typeUnique jf fn).pi
  exact ⟨jx.conv dom,(cod.symm.plugBoth _).trans out⟩

#print axioms typeUnique
end Yuta.Typing
