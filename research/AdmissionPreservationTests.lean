import research.JointDerivationTests
import research.TotalDecisionTests
import research.JointDerivation

namespace Yuta.Decision.Total.Boundary
open Yuta.Typing (MayShare TypesWith Listed)
open Yuta.Typing.Ordered (asSig)
open Yuta.Term Yuta.Metatheory Quantitative

def escape := Expr.app (.lam .once reuse (.univ 1)
    (.lam .many .index (.univ 0) (.var 1))) (.var 0)
def escaped := Expr.lam .many .index (.univ 0) (.var 1)
def result := Expr.pi .many .index (.univ 0) (.univ 1)

theorem captureGap :
    Joint {} (ctx lin) (ctx lin) true escape result bill ∧
    ¬ InBudget (resources {} (ctx lin)) bill ∧
    Star escape escaped ∧ ¬ ∃ u, Joint {} (ctx lin) (ctx lin) true escaped result u := by
  have f : Formed {} (ctx lin) := .cons .nil (.univ (l := 1))
  have share : MayShare (TypesWith Listed (asSig {})) (Shareable []) (ctx lin) ⟨reuse,.univ 1⟩ := by
    unfold MayShare; rw [ite_eq_left (by decide)]
    exact ⟨_,⟨f,⟨_,.univ⟩,.refl,fun p => Compute.starSettled p (by simp [Compute.settled])⟩,trivial⟩
  let g := (⟨reuse,.univ 1⟩ : Binder) :: ctx lin
  have x := Joint.var (d := {}) (g := ctx lin) (h := ctx lin) (l := true) (i := 0)
    (b := ⟨lin,.univ 1⟩) rfl rfl
  have y := Joint.var (d := {}) (g := .index (.univ 0)::g) (h := .index (.univ 0)::g)
    (l := true) (i := 1) (b := ⟨reuse,.univ 1⟩) rfl rfl
  simp only [lift,mapVars] at x y
  have c : Yuta.Admission.Demand.closure true (Capture (resources {} g)) .many .index (delta 1) := by
    intro _; refine ⟨by decide,?_⟩
    rintro _ (_|_|i) b found <;> cases found <;> rfl
  have inner := Joint.lam (a := .univ 0) (by exact True.intro) .univ y c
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
    Joint {} (ctx lin) (ctx lin) true (.var 0) (.univ 1) (delta 0) ∧
    InBudget (resources {} (ctx lin)) (delta 0) ∧
    ¬ ∃ u, Joint {} [] [] true (run injectBad (.var 0)) (run injectBad (.univ 1)) u := by
  refine ⟨⟨?_,⟨unsafeSubstitution.1.2.1.linear,?_,?_⟩,fun _ _ _ => Tests.reuseJudgment.2.2.1⟩,
    fun _ _ i => Fin.elim0 i,unsafeSubstitution.2.1,unsafeSubstitution.2.2.1,?_⟩
  · intro i a e; cases i <;> simp [ctx] at e
    subst a; simp only [lift,mapVars,runUniv]; exact Tests.reuseJudgment.2.1
  · intro e i z; simp at z
  · intro _ _ _ _ e; simp at e
  · rw [runVar]; rintro ⟨_,j⟩
    have z := j.project.2
    unfold injectBad Tests.opaqueReuse at z
    rw [Allow] at z
    obtain ⟨_,_,_,_,p,_⟩ := z
    rw [Allow] at p; exact opaqueDenied p.1

#print axioms captureGap
#print axioms substitutionGap
end Yuta.Decision.Total.Boundary

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory

-- No predicate insensitive to the content of a derivation can turn
-- the type and the Spends bill alone into the admission decision.
theorem policyGap :
    ∃ q : Request, ∃ x y u, Account {} q.ctx x q.expected u ∧
      Account {} q.ctx y q.expected u ∧ accepts {} q x = true ∧ accepts {} q y = false := by
  refine ⟨⟨[],.univ 1⟩,.univ 0,Tests.opaqueReuse,Yuta.Metatheory.zero,
    ⟨.univ,.univ,fun i => Fin.elim0 i⟩,
    ⟨Tests.reuseJudgment.2.1,Tests.reuseJudgment.2.2⟩,?_,?_⟩
  · apply (accepts_iff ..).mpr
    exact ⟨builtEmpty,Yuta.Metatheory.zero,⟨.nil,⟨_,.univ⟩,.univ,trivial,
      ⟨Yuta.Metatheory.zero,by change Allow _ _ _ (.univ 1) _; rw [Allow]; rfl⟩,
      (by rw [Allow]; rfl)⟩,fun i => Fin.elim0 i⟩
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨_,_,_,_,_,_,j,_⟩ := (accepts_joint ..).mp h
    apply Boundary.substitutionGap.2.2.2.2
    rw [runVar,runUniv]
    exact ⟨_,j⟩

theorem noAccountClassifier :
    ¬ ∃ f : Request → Uses → Prop, ∀ q t u, Account {} q.ctx t q.expected u →
      (accepts {} q t = true ↔ f q u) := by
  rintro ⟨f,h⟩
  obtain ⟨q,x,y,u,s,t,a,b⟩ := policyGap
  have eq := (h q y u t).mpr ((h q x u s).mp a)
  rw [b] at eq; contradiction

theorem cannotDropPolicy :
    ¬ (∀ e q t u, Built e → Account e q.ctx t q.expected u → accepts e q t = true) := by
  intro k
  exact noAccountClassifier ⟨fun _ _ => True,fun _ _ _ h => iff_true_intro (k _ _ _ _ builtEmpty h)⟩

#print axioms noAccountClassifier
#print axioms cannotDropPolicy
end Yuta.Decision.Total

namespace Yuta.Metatheory.Usage
open Yuta.Term Yuta.Typing.Ordered
open Yuta.Typing (TypesWith Listed flat)

/-- Lookup chooses the first declaration, but usage may still charge the second. -/
theorem secondHomonym :
    let x : Yuta.Term.Entry := ⟨"x",⟨.linear,.univ 0⟩,.external⟩
    let y : Yuta.Term.Entry := ⟨"x",⟨.linear,.univ 0⟩,.moduleInput⟩
    let d : Env := {globals := [x,y]}
    ¬ UniqueNames d.globals ∧
      Yuta.Typing.Spends (flat (asSig d)) [] (.global "x") (delta 1) ∧
      Reduced d [] (.global "x") (delta 1) := by
  intro x y d
  have ok : AgreeGlobals d := by
    intro e he f hf _
    simp [d] at he hf
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> exact .refl _
  have j : TypesWith Listed (asSig d) [] (.global "x") (.univ 0) :=
    .global (listedEntry (e := y) (i := 1) (by simp [d]) rfl)
  have u : Spends d [] (.global "x") (delta 1) := .global (e := y) (i := 1) (by simp [d]) rfl
  have sc : d.scoped = true := by simp [d,x,y,Env.scoped,fixedAt,mapVars]
  refine ⟨fun h => ?_,(spends_iff ok).mp u,multiFrom sc ok j (.cons (.same _) .refl) u ?_⟩
  · have bad := congrArg Yuta.Term.Entry.source (h x (by simp [d]) y (by simp [d]) rfl)
    contradiction
  · intro i b e
    match i with
    | 0 => cases e; decide
    | 1 => cases e; decide
    | i+2 => simp [resources,d] at e

#print axioms secondHomonym
end Yuta.Metatheory.Usage
