import research.Four.Basic
import research.Ecosystem

namespace Yuta.Four
open Yuta.Term Yuta.Metatheory Yuta.Decision.Total
open YutaUsage (Mode Fits)
open Yuta.Typing (Types)
variable {d : Yuta.Typing.Sig} {g h : Ctx}

/-- Which questions need to be asked to recover a mode? -/
def probe (m : Mode) : Bool × Bool × Bool × Bool :=
  (decide (Fits m 0),decide (Fits m 1),decide (Fits m (Mode.pass .erased).weight),
   Yuta.Admission.marks (frame1 m) 0)

private theorem six (p : Mode → Prop)
    (a : p .index) (b : p .copied) (c : p (.pass .linear))
    (e : p (.pass .erased)) (r : p (.pass .reuse)) (g : p (.pass .ghostReuse)) : ∀ m, p m := by
  intro m
  cases m with
  | index => exact a
  | copied => exact b
  | pass m => cases m <;> assumption

theorem recoverMode : ∀ x y, probe x = probe y ↔ x = y := by
  apply six <;> apply six <;> decide

theorem budgetAlone :
    (∀ u, Fits .index u ↔ Fits .copied u) ∧
    Yuta.Admission.marks (frame1 .index) 0 ≠ Yuta.Admission.marks (frame1 .copied) 0 :=
  ⟨fun _ => Iff.rfl,by decide⟩

/-- Recover scoping and the lifted types up to conversion. -/
def Refines (d : Yuta.Typing.Sig) (g h : Ctx) :=
  ∀ i A, Types d g (.var i) A → Types d h (.var i) A

theorem tests (ok : Yuta.Typing.Tidy d) :
    Refines d g h ↔ ∀ t A, Types d g t A → Types d h t A := by
  constructor
  · intro vars t A j
    have m : Yuta.Typing.Maps d Expr.var g h := by
      intro i b e
      rw [idRun]
      exact vars i _ (.var e)
    simpa only [idRun,id_eq] using Yuta.Typing.substitution ok j m
  · exact fun all i => all (.var i)

theorem reconstruct :
    Refines d g h ↔ ∀ i b, g[i]? = some b → ∃ c, h[i]? = some c ∧
      Join (lift (i+1) c.ty) (lift (i+1) b.ty) := by
  constructor
  · intro vars i b f
    obtain ⟨a,o,eq⟩ := (vars _ _ (.var f)).origin
    cases o; rename_i c hc
    exact ⟨c,hc,eq⟩
  · intro incl i A j
    obtain ⟨a,o,eq⟩ := j.origin
    cases o; rename_i b hb
    obtain ⟨c,hc,k⟩ := incl i b hb
    exact .conv (.var hc) (k.trans eq)

theorem modeInvisible (ok : Yuta.Typing.Tidy d) (m n : Mode) (t A : Expr) :
    Types d (frame1 m) t A → Types d (frame1 n) t A := by
  apply (tests ok).mp
  apply reconstruct.mpr
  intro i b e
  cases i with
  | zero => cases e; exact ⟨⟨n,.univ 0⟩,rfl,.refl _⟩
  | succ => simp [frame1] at e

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
  have f : Irreducible first := by intro _ e; cases e
  have s : Irreducible second := by
    intro _ e
    cases e with
    | piL p | piR p => cases p
  rintro ⟨z,l,r⟩
  have eq := (irreducibleFixed f l).trans (irreducibleFixed s r).symm
  cases eq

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
