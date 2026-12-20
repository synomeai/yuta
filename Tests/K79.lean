import research.K79
namespace Research.K79.Tests
open K78 K76.Shares

def zero : Heap := fun _ => 0
def allow : Permit := fun _ _ => true
def inc (g : Heap) (b : Bool) := ask (.put b (ticket g b)) (fun _ => ret b)
def readA := ret false
def writeA := inc zero false
def writeB := inc zero true

example : (issue zero writeA).isSome := rfl
example : linkPair zero writeA writeA = none := rfl
example : (linkPair zero writeA writeB).isSome := rfl
example : (linkPair zero readA readA).isSome := rfl
example : linkPair zero readA writeA = none := rfl
example : (linkPair zero readA writeB).isSome := rfl
example : linkPair zero (ask .peek (fun _ => ret true)) writeA = none := rfl
example : linkPair zero (wrong zero false) writeB = none := rfl
example : linkPair (bump zero false) writeA writeB = none := rfl

-- A successful execution invalidates the old source, although a new grant
-- can authorize identical code. Denial permits the unchanged source.
example : launch zero (total zero) writeA = build writeA := rfl
example : launch (bump zero false) (total (bump zero false)) writeA = none := rfl
example : launch (bump zero false) (total (bump zero false)) (inc (bump zero false) false)
    = build writeA := rfl
example : execute direct (fun _ _ => false) zero 0 writeA =
    some ([false],zero,1,payload 0) := rfl
example : Valid zero (ask (.put false (ticket zero false))
    (fun success => if success then ret false else writeA)) :=
  ⟨rfl,trivial,rfl,trivial,trivial⟩
example : Valid zero (K76.bind writeA (fun _ _ => writeB)) ∧
    Valid zero (K76.bind writeB (fun _ _ => writeA)) :=
  bothOrders ⟨rfl,trivial,trivial⟩ ⟨rfl,trivial,trivial⟩ ((exactFit ..).mp rfl)

-- Loan, provider exchange, return. The same slot must be moved back.
def owner := left zero (demand readA)
def borrower := right zero (demand readA)
def returned := move borrower owner (fun k _ => decide (k = key zero false))
example : join (current zero) returned.1 returned.2 (total zero) :=
  transfer ((comm ..).mp (splitSlots zero (demand readA))) _
example : launch zero owner writeA = none := rfl
example : launch zero borrower writeA = none := rfl
example : launch zero returned.2 writeA = build writeA := rfl
example : launch zero returned.1 readA = none := rfl
example : ¬ valid (current (bump zero false)) borrower :=
  cannotRotate zero false borrower (j := 1) (by decide)
example : ¬ join (current zero) owner owner (total zero) := by
  intro h
  have bad : 1+1 ≤ 1 := noDouble h (key zero false) 0
  omega

example (h : Heap) (a : Permit) (i : Nat) :
    let c := emitTree (.pack (some (.var 0)) none) readA
    join (current zero) owner borrower (total zero) ∧
    exec direct a h i c = exec packed a (migrate h) i c :=
  migrateLive h zero owner borrower (splitSlots ..) (x := readA) rfl (fun _ _ => rfl)

-- Explicit handoff accepts a sequential read then write even though a
-- permanent independent reservation of both would require three shares.
example : Valid zero (K76.bind readA (fun _ _ => writeA)) := ⟨rfl,trivial,trivial⟩

-- Resource separation need not imply equality of results under reordering.
def first : Permit := fun i _ => decide (i = 0)
example : execute direct first zero 0 (K76.bind writeA (fun _ _ => writeB)) =
    some ([true,false],bump zero false,2,payload 0) := rfl
example : execute direct first zero 0 (K76.bind writeB (fun _ _ => writeA)) =
    some ([true,false],bump zero true,2,payload 0) := rfl
end Research.K79.Tests
