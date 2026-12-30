import CheckedRights

namespace OneContext.CheckedRights.Tests
open UK2 UK3 Param
open YutaUsage (Mode Q)

def U := Expr.univ 0
def lin := Mode.pass .linear
def loan := Mode.pass .reuse

-- Support alone cannot tell one use from two, even in a one-slot frame.
def single : Scope := {names := [lin]}
def once := delta 0
def dup := plus once once
theorem lostMultiplicity :
    (∀ j, used once j ↔ used dup j) ∧
    Budget single.frame once ∧ ¬ Budget single.frame dup := by
  refine ⟨?_,?_,?_⟩
  · intro j
    change _ ↔ (once j).get 1 + (once j).get 1 ≠ 0
    unfold used
    cases (once j).get 1 <;> decide
  · intro j b h
    cases j with
    | zero => cases h; decide
    | succ => cases h
  · intro h
    have k : 2 ≤ 1 := (h 0 ⟨lin,U⟩ rfl 1).2
    contradiction

-- Same apparent availability after one or two draws. Keeping only the
-- final availability bit would silently accept the second draw.
theorem lostOverflow :
    left single once 0 = left single dup 0 ∧
    (once 0).get 1 ≠ (dup 0).get 1 := by decide

-- The same one draw may transfer a name, or consume its outer shell.
theorem transferOrOpen :
    single.consume (.var 0) = none ∧
    single.consume (.app (.var 0) U) = some 0 ∧
    ({names := [loan]} : Scope).consume (.app (.var 0) U) = none ∧
    plus (delta 0) zero = delta 0 := ⟨rfl,rfl,rfl,plusZero _⟩

-- A branch join is not sequential addition.
theorem exclusiveAlternatives :
    (spent [([],delta 0),([],delta 0)] 0).get 1 = .once ∧
    (plus (delta 0) (delta 0) 0).get 1 = .many := ⟨rfl,rfl⟩

-- Even the same runtime count need not satisfy the logical channel.
theorem erasedChannel :
    ((Mode.pass .erased).weight.get 1 = (0 : Count).get 1) ∧
    YutaUsage.Fits (.pass .erased) (Mode.pass .erased).weight ∧
    ¬ YutaUsage.Fits (.pass .erased) 0 := by decide


-- A checked transfer and a checked elimination have the same usage.
theorem sameBillDifferentInstruction (k : Fams) (s : Scope)
    (slot : s.names[0]? = some lin) {ty result : Expr} {u v : Uses}
    (f : TermOK k s (.var 0) ty u) (call : TermOK k s (.app (.var 0) U) result v) :
    u = v ∧ s.consume (.var 0) = none ∧ s.consume (.app (.var 0) U) = some 0 := by
  have a := f.admit
  have b := call.admit
  refine ⟨?_,rfl,Scope.consume_iff.mpr ⟨rfl,slot⟩⟩
  cases a
  cases b with
  | app _ _ l r _ =>
    cases l
    cases r
    funext j
    simp only [plus,times,UK3.zero,timesNone,plusNone]

-- No total decoder can recover which child owned a linear ticket from
-- the sum alone. This does not apply when the premises are available.
theorem cannotRecoverLeft :
    ¬ ∃ getLeft : Uses → Bool, ∀ x y, Budget single.frame (plus x y) →
      (getLeft (plus x y) = true ↔ used x 0) := by
  rintro ⟨get,h⟩
  have ok : Budget single.frame (plus once zero) := by rw [plusZero]; exact lostMultiplicity.2.1
  have a := (h once zero ok).mpr (by unfold used; decide)
  have b := h zero once (by rw [plusComm]; exact ok)
  rw [plusComm] at b
  exact (b.mp a) rfl


-- A shared address is never transferred. The other two cells are owned
-- by slots 0 and 1, with physical addresses unrelated to slot order.
private def owner : Nat → Option Nat
  | 8 => some 0
  | 2 => some 1
  | _ => none

#guard Ledger.select none owner (fun _ => some 7) 3 == (none,none)
#guard Ledger.select (some 0) owner (fun _ => some 7) 8 == (some 7,none)
#guard Ledger.select (some 0) owner (fun _ => some 7) 2 == (none,some 7)

#print axioms Ledger.checkedSplit
#print axioms Ledger.select_eq
#print axioms sameBillDifferentInstruction
#print axioms cannotRecoverLeft
end OneContext.CheckedRights.Tests
