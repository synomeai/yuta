import Yuta.Kernel_IncrementalQuery
import Yuta.Kernel_EnvironmentNormalization
import Yuta.Kernel_ResourceReduction

namespace Yuta.EvaluationModel.Boundary

-- A statement about arbitrary deterministic machines, independent of code generation.
def run {A S : Type} (step : S → A → S) (s : S) (xs : List A) := xs.foldl step s

theorem simulate {A C S : Type} {f : C → A → C} {g : S → A → S} {R : C → S → Prop}
    (step : ∀ c s, R c s → ∀ a, R (f c a) (g s a))
    {c : C} {s : S} (init : R c s) (xs : List A) :
    R (run f c xs) (run g s xs) := by
  induction xs generalizing c s with
  | nil => exact init
  | cons a xs ih => exact ih (step c s init a)

-- Private representations may differ. The trace is the actual public result
-- of each step, and cannot be chosen by a proof-local decoder.
theorem traceAgreement {A C S Y : Type} {f : C → A → C} {g : S → A → S}
    {emit : C → A → Y} {expected : S → A → Y} {R : C → S → Prop}
    (step : ∀ c s, R c s → ∀ a, R (f c a) (g s a) ∧ emit c a = expected s a)
    {c : C} {s : S} (init : R c s) (xs : List A) (a : A) :
    emit (run f c xs) a = expected (run g s xs) a :=
  (step _ _ (simulate (f := f) (g := g)
    (fun u v h b => (step u v h b).1) init xs) a).2

-- A private decoder alone can hide a wrong public result even if bijective.
example : (∀ x : Bool, (!(!x)) = x) ∧ (∃ x : Bool, (!x) ≠ x) := by
  exact ⟨fun x => by cases x <;> rfl, false, by decide⟩

-- A final observation alone need not suffice as induction hypothesis.
example : ∃ (view : Nat → Nat) (next : Nat → Nat) (x y : Nat),
    view x = view y ∧ view (next x) ≠ view (next y) :=
  ⟨(· / 2),Nat.succ,0,1,by decide⟩

-- The receiver resolves the reference semantics. Both providers must
-- implement this deterministic relation at the supplied input.
open Yuta.ProgramEvaluation.Increment in
theorem anchored {K V X Y : Type} (q : Q K V (X → Y → Prop))
    (receiver left right : Q.World K V)
    (hl : Q.Agrees left (q.run receiver).2) (hr : Q.Agrees right (q.run receiver).2)
    (det : ∀ x a b, (q.run receiver).1 x a → (q.run receiver).1 x b → a = b)
    (x : X) (a b : Y) (ha : (q.run left).1 x a) (hb : (q.run right).1 x b) :
    a = b := by
  rw [Q.same q receiver left hl] at ha
  rw [Q.same q receiver right hr] at hb
  exact det x a b ha hb

#print axioms simulate
#print axioms traceAgreement
#print axioms anchored
end Yuta.EvaluationModel.Boundary
