import research.Four.Basic
import research.Ecosystem

namespace Yuta.Four
open Yuta.Term Yuta.Metatheory Yuta.Decision.Total
open YutaUsage (Grant Fits)
open Yuta.Typing (Types)
variable {d : Yuta.Typing.Sig} {g h : Ctx}

/-- Which questions need to be asked to recover a mode? -/
def probe (m : Grant) : Bool × Bool × Bool × Bool :=
  (decide (Fits m 0),decide (Fits m Grant.mixed.weight),decide (Fits m (Grant.erased).weight),
   Yuta.Admission.marks (frame1 m) 0)

theorem recoverMode : Function.Injective probe := by
  intro x y
  rcases x.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases y.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem budgetAlone :
    (∀ u, Fits .index u ↔ Fits .copied u) ∧
    Yuta.Admission.marks (frame1 .index) 0 ≠ Yuta.Admission.marks (frame1 .copied) 0 :=
  ⟨fun _ => Iff.rfl,by decide⟩

theorem modeInvisible (ok : Yuta.Typing.Tidy d) (m n : Grant) (t A : Expr) :
    Types d (frame1 m) t A → Types d (frame1 n) t A := by
  intro j
  simpa only [idRun,id_eq] using Yuta.Typing.substitution ok j (frameMap d m n)

/-- Two closed, paid solutions to exactly the same request. -/
def first : Expr := .univ 0
def second : Expr := .pi .many .index first first

theorem nonunique :
    Paid {} [] first (.univ 1) ∧ Paid {} [] second (.univ 1) ∧ ¬ Join first second := by
  have b : Yuta.Typing.Budget (Yuta.Typing.frame {} []) zero := by
    intro i x e
    change ([] : Ctx)[i]? = some x at e
    simp at e
  refine ⟨⟨.univ,zero,.univ,b⟩,⟨.pi .univ .univ,zero,.pi,b⟩,?_⟩
  intro h
  cases Canonical.Join.head h rfl rfl

/-- A normalized open term need not remain normal after a filling. -/
def use : Expr := .app (.var 0) first
def provider : Sub := fun _ => .lam .many .index (.univ 1) (.var 0)

theorem exposed : Irreducible use ∧ Red (run provider use) first := by
  constructor
  · intro _ e
    cases e with
    | appL p | appR p => cases p
  · have p : Red (.app (.lam .many .index (.univ 1) (.var 0)) first)
        (Yuta.Term.subst [first] (.var 0)) := .beta
    simpa [use,run,mapVars,atDepth,provider,first,Yuta.Term.subst,lift_zero] using p

open Yuta.Ecosystem

/-- Same maintenance actions, judgment of today's state and outcomes.
Only the events demanded by the receiver change. -/
def today : System Bool Unit Bool := {rebuild with required := fun _ _ => False}

theorem policy :
    today.good = rebuild.good ∧ today.authorized = rebuild.authorized ∧
    today.outcome = rebuild.outcome ∧ Viable today false ∧ ¬ Viable rebuild false :=
  ⟨rfl,rfl,rfl,⟨fun _ => True,fun _ _ => ⟨trivial,fun _ h => h.elim⟩,trivial⟩,lostSource⟩
end Yuta.Four
