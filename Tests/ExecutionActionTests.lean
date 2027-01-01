import Yuta.Ownership_ExecutionActionWalk
import Tests.ExecutionIssuedTests

namespace Yuta.Admission.Actions.Tests
open Yuta.Term Yuta.Metatheory Yuta.Typing Surface.Machine
open YutaUsage (Grant Q)

-- The general action laws recover both channels of a consumed slot,
-- for any issued payload and an arbitrary residual action.
example {d : Fams} {s : Scope} {t : Expr} {α : Type} (q : Issued d s t α)
    {i : Nat} (hit : q.consume = some i) (a : Actions.Action) :
    Action.draw q.cost.den = (Action.one i).add a ↔ a = Action.draw q.remaining := by
  rw [Action.split_iff,Action.denOne,q.residual_iff hit,eq_comm (a := a),Action.draw_eq,eq_comm]

example (s t : Sparse) : (s.add t).action = s.action.add t.action := by
  rw [Sparse.action_eq,Action.denAdd,Sparse.denAdd]
  simp only [Sparse.action,Action.drawDen]

-- The counterexamples for ordinary uses also hold for arbitrary incoming
-- counts. Test the conversion, without running the same checker suite twice.
open IssuedOnly.Tests (single)
def once := Action.one 0
def dup := once.add once

theorem lostMultiplicity :
    (∀ j, used once.den j ↔ used dup.den j) ∧
    Budget single.frame once.den ∧ ¬ Budget single.frame dup.den := by
  rw [dup,Action.denAdd,once,Action.denOne]
  exact IssuedOnly.Tests.lostMultiplicity

theorem lostOverflow :
    IssuedOnly.left single once.den 0 = IssuedOnly.left single dup.den 0 ∧
    (once.den 0).get 1 ≠ (dup.den 0).get 1 := by
  rw [dup,Action.denAdd,once,Action.denOne]
  exact IssuedOnly.Tests.lostOverflow

#print axioms lostMultiplicity
#print axioms lostOverflow
end Yuta.Admission.Actions.Tests
