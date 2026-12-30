import SeqIssue
namespace OneContext.SeqIssue.Tests
open UK2 UK3 Param Surface.Machine Research.Ownership
open YutaUsage (Mode)
def lin := Mode.pass .linear
def U := Expr.univ 0
-- Ownership cannot be assigned from the total. Both allocations below
-- use the same linear name, cost and instruction shape.
theorem noSideFromTotal :
    ¬ ∃ choose : Uses → Bool, ∀ u v, (plus u v 0).get 1 = .once →
      (choose (plus u v) = true ↔ used u 0) := by
  rintro ⟨choose,spec⟩
  have l := (spec (delta 0) zero rfl).mpr (by unfold used; decide)
  have r := spec zero (delta 0) rfl
  rw [plusComm] at r
  exact (r.mp l) rfl

-- A suffix of Hands cannot be checked against the entire root budget.
def single : Scope := {names := [lin]}
theorem suffixCounterexample :
    Budget single.frame (plus (delta 0) zero) ∧ ¬ Budget single.frame zero := by
  constructor
  · intro j b h
    cases j with
    | zero => cases h; decide
    | succ => cases h
  · intro h
    have bad := (h 0 ⟨lin,U⟩ rfl).exact rfl
    have e := congrArg (fun d : Count => d.get 1) bad
    cases e

-- Both children could claim the same ticket before budget validation.
theorem premature :
    let p := CheckedRights.Ledger.piece (ticket 0 4) some (delta 0)
    p 0 = some 4 ∧ ¬ Research.Ownership.Join p p (ticket 0 4) := by
  refine ⟨rfl,fun h => ?_⟩
  rcases h 0 with ⟨e,_⟩|⟨e,_⟩ <;> cases e

-- A constant function still captures the frame structurally.
example : evalAt 1 [] (.fn .absent) ≠ evalAt 1 [.absent] (.fn .absent) := by
  intro h
  cases h

#print axioms premature
#print axioms noSideFromTotal
#print axioms suffixCounterexample
end OneContext.SeqIssue.Tests
