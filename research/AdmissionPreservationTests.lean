import research.JointDerivationTests
import research.TotalDecisionTests
import research.JointDerivation

namespace Yuta.Decision.Total.Boundary
open Yuta.Term Yuta.Metatheory Quantitative

def escape := Expr.app (.lam .once reuse (.univ 1)
    (.lam .many .index (.univ 0) (.var 1))) (.var 0)
def escaped := Expr.lam .many .index (.univ 0) (.var 1)
def result := Expr.pi .many .index (.univ 0) (.univ 1)

theorem captureGap :
    Unified {} (ctx lin) escape result bill ∧
    ¬ InBudget (resources {} (ctx lin)) bill ∧
    Star escape escaped ∧ ¬ ∃ u, Unified {} (ctx lin) escaped result u := by
  have f : Formed {} (ctx lin) := .cons .nil (.univ (l := 1))
  have share : MayShare {} (ctx lin) ⟨reuse,.univ 1⟩ := by
    unfold MayShare; rw [ite_eq_left (by decide)]
    exact ⟨_,⟨f,⟨_,.univ⟩,.refl,fun p => Compute.starSettled p (by simp [Compute.settled])⟩,trivial⟩
  let g := (⟨reuse,.univ 1⟩ : Binder) :: ctx lin
  have x := Joint.var (d := {}) (g := ctx lin) (h := ctx lin) (l := true) (i := 0)
    (b := ⟨lin,.univ 1⟩) rfl rfl
  have y := Joint.var (d := {}) (g := .index (.univ 0)::g) (h := .index (.univ 0)::g)
    (l := true) (i := 1) (b := ⟨reuse,.univ 1⟩) rfl rfl
  simp only [lift,mapVars] at x y
  have c : LambdaOK {} g true .many .index (delta 1) := by
    intro _; refine ⟨by decide,?_⟩
    intro _ i
    have z : i.val = 0 ∨ i.val = 1 := by have z : i.val < 2 := i.isLt; omega
    rcases z with z|z
    · left; have : i = ⟨0,by decide⟩ := Fin.ext z; subst i; rfl
    · right; rw [z]; rfl
  have inner := Joint.lam (a := .univ 0) (by simp [MayShare]) .univ y c
  have fn := Joint.lam (k := .once) share .univ inner (fun _ => ⟨by decide,by intro e; contradiction⟩)
  have z := Joint.app fn (.refl _) ⟨f,fn.project.1,fun p => Compute.starSettled p
    (by simp [Compute.settled])⟩ (x := .var 0) (v := delta 0) (by rw [runEmpty]; exact x)
  simp only [Yuta.Term.subst,mapVars] at z
  refine ⟨?_,fun b => (by decide : ¬ YutaUsage.Fits lin (bill 0)) (b ⟨0,by decide⟩),
    .cons (.beta (.same _) (.same _)) ?_,fun ⟨_,j⟩ => captureDenied _ j.project.2⟩
  · have e : tail (tail (delta 1)) = Yuta.Metatheory.zero := by
      funext i; simp [delta,tail,Yuta.Metatheory.zero]
    rw [e] at z; exact z
  · simp [Yuta.Term.subst,mapVars,lift,escaped]; exact .refl

def injectBad : Sub := fun _ => Tests.opaqueReuse

theorem substitutionGap :
    Assignment {} injectBad (ctx lin) [] discardAll ∧ Safe {} (ctx lin) [] discardAll ∧
    Unified {} (ctx lin) (.var 0) (.univ 1) (delta 0) ∧
    InBudget (resources {} (ctx lin)) (delta 0) ∧
    ¬ ∃ u, Unified {} [] (run injectBad (.var 0)) (run injectBad (.univ 1)) u := by
  refine ⟨⟨?_,⟨unsafeSubstitution.1.2.1.linear,?_,?_⟩,fun _ _ _ => Tests.reuseJudgment.2.2.1⟩,
    fun _ _ i => Fin.elim0 i,unsafeSubstitution.2.1,unsafeSubstitution.2.2.1,?_⟩
  · intro i a e; cases i <;> simp [ctx] at e
    subst a; simp only [lift,mapVars,runUniv]; exact Tests.reuseJudgment.2.1
  · intro e i z; simp at z
  · exact fun _ _ _ _ _ => .inr rfl
  · rw [runVar]; rintro ⟨_,j⟩
    have z := j.project.2
    unfold injectBad Tests.opaqueReuse at z
    rw [Allow] at z
    obtain ⟨_,_,_,_,p,_⟩ := z
    rw [Allow] at p; exact opaqueDenied p.1

#print axioms captureGap
#print axioms substitutionGap
end Yuta.Decision.Total.Boundary
