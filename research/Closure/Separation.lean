import research.Closure.Cut
import research.Closure.Cycles
namespace Yuta.Closure.Separation
open Yuta.Term Yuta.Metatheory Yuta.Admission Cut
open YutaUsage (Mode Fits)

def d : Fams := { sig := {} }
def input : Item := ⟨.pass .reuse,.univ 1,none⟩
abbrev s := scope [input]

theorem formed : Built d [input] := by
  apply BuiltWith.cons .nil
  exact ⟨⟨2,.univ⟩,⟨_,.useUniv⟩,fun _ h => by cases h⟩

def drop (b : Mode) := call .many b (.univ 1) (.univ 0) (.var 0)
def cost (b : Mode) := plus (times b.weight (delta 0)) (tail Yuta.Metatheory.zero)
def accepts (b : Mode) := ∃ u, Holds (.ok d s (drop b) (.univ 1) u)

theorem sameStep (b : Mode) : Holds (.step (drop b) (.univ 0)) := by
  have p : Holds (.step (drop b) (Yuta.Term.subst [.var 0] (.univ 0))) := build (.step_fire .fn)
  simpa [Yuta.Term.subst,mapVars] using p

theorem paid (b : Mode) (free : Fits b 0) (ordinary : b ≠ .copied) :
    Holds (.ok d s (drop b) (.univ 1) (cost b)) := by
  have j : Yuta.Typing.Types d.sig s.ctx (s.at_ (.var 0)) (s.at_ (.univ 1)) := by
    have h := Yuta.Typing.Derivation.var (conversion := true) (d := d.sig) (g := s.ctx) (i := 0)
      (b := ⟨.pass .reuse,.univ 1⟩) rfl
    simpa [Scope.at_,scope,Scope.add,Scope.bind,input,place,up,lift,mapVars] using h
  apply acceptance.mpr
  refine ⟨?_,?_,?_⟩
  · simp only [drop,call,Scope.at_,place]
    exact .univ
  · refine .redex ?_ ⟨2,.univ⟩ j (fun e => (ordinary e).elim)
      .useUniv (.useVar (by decide)) .useUniv (fun _ => free)
    intro _
    exact ⟨_,.refl,by simp [Scope.at_,place,copies]⟩
  · change Yuta.Typing.Budget [⟨.pass .reuse,.univ 0⟩] _
    rintro (_|i) c e
    · cases e
      cases b with
      | index | copied => decide
      | pass m => cases m <;> decide
    · simp at e

theorem unique {b u} (p : Holds (.ok d s (drop b) (.univ 1) u)) :
    Fits b 0 ∧ u = cost b := by
  have a := (acceptance.mp p).admit
  unfold drop call at a
  cases a with
  | useApp h => cases h
  | useRedex _ _ _ _ _ v w fit =>
    cases v
    cases w
    exact ⟨fit rfl,rfl⟩

theorem difference :
    accepts .index ∧ accepts (.pass .reuse) ∧ ¬ accepts (.pass .linear) ∧
    cost .index ≠ cost (.pass .reuse) := by
  refine ⟨⟨_,paid _ (by decide) (by decide)⟩,⟨_,paid _ (by decide) (by decide)⟩,?_,?_⟩
  · rintro ⟨u,h⟩
    exact (by decide : ¬ Fits (.pass .linear) 0) (unique h).1
  · intro e
    have p := congrArg (fun u : Uses => (u 0).get 0) e
    cases p

/-- No cost function of the placed term and its type suffices, even at
this one checked environment with a fixed output and unique budgets. -/
theorem noBill :
    ¬ ∃ f : Expr → Expr → Uses, ∀ b, accepts b →
      Holds (.ok d s (drop b) (.univ 1) (f (s.at_ (drop b)) (.univ 1))) := by
  rintro ⟨f,h⟩
  obtain ⟨p,q,_,ne⟩ := difference
  have eq (b : Mode) : s.at_ (drop b) = .univ 0 := by
    simp only [drop,call,Scope.at_,place]
  have l := (unique (h _ p)).2
  have r := (unique (h _ q)).2
  rw [eq] at l r
  exact ne (l.symm.trans r)
end Yuta.Closure.Separation
