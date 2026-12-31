import research.ResourceOrigin.Equivalence
import research.Closure.Separation

namespace Yuta.Origin.Real
open Yuta.Term Yuta.Metatheory Yuta.Admission YutaUsage Closure.Separation

def ty (b c : Mode) := Expr.sigma b c (.univ 1) (.univ 1)
def useTwice (b c : Mode) := Expr.pack (ty b c) (.var 0) (.var 0)
def amount (b c : Mode) := plus (times b.weight (delta 0)) (times c.weight (delta 0))

theorem pairOK (b c : Mode) (hb : b ≠ .copied) (hc : c ≠ .copied) :
    TermOK d s (useTwice b c) (ty b c) (amount b c) := by
  have j : Yuta.Typing.Types d.sig s.ctx (.var 0) (.univ 1) := by
    have h := Yuta.Typing.Derivation.var (conversion := true) (d := d.sig) (g := s.ctx) (i := 0)
      (b := ⟨.pass .reuse,.univ 1⟩) rfl
    simpa [lift,mapVars] using h
  have give (v : Mode) (h : v ≠ .copied) : Gives d.sig s.ctx v (s.at_ (.var 0)) :=
    fun e => (h e).elim
  refine ⟨?_,?_,?_⟩
  · simp only [Scope.at_,useTwice,ty,place]
    refine .pack (a := .univ 1) (e := .univ 1) (b := b) (c := c)
      (.sigma (l := 2) (r := 2) .univ .univ) (.refl _) (.cons ?_ (.cons ?_ .nil))
    · simpa [s,scope,Scope.add,Scope.bind,input,up,Yuta.Term.subst,mapVars] using j
    · simpa [s,scope,Scope.add,Scope.bind,input,up,Yuta.Term.subst,mapVars] using j
  · refine .usePack (b := b) (c := c) (s := ty b c) (l := .univ 1) (r := .univ 1) ?_
      (.useSigma (fun _ => ⟨_,.refl,by simp [Scope.at_,place,copies]⟩)
        (fun _ => ⟨_,.refl,by simp [Scope.at_,place,copies]⟩) .useUniv .useUniv)
      (.useVar (by decide)) (.useVar (by decide)) (give b hb) (give c hc)
    simp only [ty,Scope.at_,place]; exact .refl _
  · change Yuta.Typing.Budget [⟨.pass .reuse,.univ 0⟩] _
    rintro (_|i) k h
    · cases h
      generalize amount b c 0 = v
      rcases casesD v with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · simp at h

theorem allSix (v : D) : ∃ t a u, TermOK d s t a u ∧ u 0 = v := by
  rcases casesD v with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨_,_,_,pairOK .index .index (by decide) (by decide),?_⟩
    apply Grade.ext; intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
  · refine ⟨_,_,_,pairOK .index (.pass .erased) (by decide) (by decide),?_⟩
    apply Grade.ext; intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
  · refine ⟨_,_,_,pairOK .index (.pass .linear) (by decide) (by decide),?_⟩
    apply Grade.ext; intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
  · refine ⟨_,_,_,pairOK (.pass .erased) (.pass .erased) (by decide) (by decide),?_⟩
    apply Grade.ext; intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
  · refine ⟨_,_,_,pairOK (.pass .linear) (.pass .erased) (by decide) (by decide),?_⟩
    apply Grade.ext; intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
  · refine ⟨_,_,_,pairOK (.pass .linear) (.pass .linear) (by decide) (by decide),?_⟩
    apply Grade.ext; intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

/-- A bare placed term and its type lose even the accept/reject answer. -/
theorem noDecision :
    ¬ ∃ decideAt : Expr → Expr → Prop, ∀ b,
      decideAt (s.at_ (drop b)) (s.at_ (.univ 1)) ↔ Rebuilt.Valid d s (drop b) (.univ 1) := by
  rintro ⟨f,h⟩
  have eq (b : Mode) : s.at_ (drop b) = .univ 0 := by
    simp only [drop,Closure.Cut.call,Scope.at_,place]
  simp only [eq,Rebuilt.least] at h
  exact difference.2.2.1 ((h (.pass .linear)).mp ((h .index).mpr difference.1))

end Yuta.Origin.Real
