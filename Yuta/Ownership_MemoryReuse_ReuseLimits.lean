import Yuta.Ownership_Memory_Acceptance

/-! Limits of destructive update. These are balanced VM heaps and explicit
    first-order observations, not claims about a compiler accepting bad code. -/
namespace Yuta.Memory.ReuseLimits
open Model

def bit (v : Nat) (n : Nat) : Box := ⟨.node "Bit" v, [], some n⟩
def wrap (n : Option Nat) (i : Nat) : Box :=
  ⟨.node "Wrap" 0, [⟨reuse,.ptr i⟩], n⟩
def heap (v n : Nat) (refs : Option Nat) : Heap :=
  [some (bit v n), some (wrap refs 0)]
def history (v : Nat) : History :=
  [(.node "Bit" v, []), (.node "Wrap" 0, [⟨reuse,.ptr 0⟩])]
def dataBit (v : Nat) := Data.node "Bit" v []
def dataWrap (v : Nat) := Data.node "Wrap" 0 [dataBit v]

theorem balanced (v : Nat) :
    Ledger (history v) (heap v 2 none) [.ptr 1,.ptr 0] ∧
    Ledger (history v) (heap v 1 (some 2)) [.ptr 1,.ptr 1] := by
  constructor
  all_goals
    refine ⟨rfl,?_,?_⟩
    · intro i b e
      match i with
      | 0 =>
        change some _ = some b at e
        cases e
        exact ⟨rfl,by simp [count,bit],by simp [vals,bit]⟩
      | 1 =>
        change some _ = some b at e
        cases e
        exact ⟨rfl,by simp [count,wrap],by simp [vals,wrap]⟩
      | _+2 => simp [cell,heap] at e
    · intro i
      match i with
      | 0 | 1 => rfl
      | n+2 => simp [rc,cell,heap,incoming,edges,fields,vals,bit,wrap]

theorem readBit (v n refs) :
    Reads (heap v n refs) (.ptr 0) (dataBit v) :=
  .node (b := bit v n) rfl rfl .nil

theorem readWrap (v n refs) :
    Reads (heap v n refs) (.ptr 1) (dataWrap v) :=
  .node (b := wrap refs 0) rfl rfl (.cons (readBit v n refs) .nil)

/-- The outer box is exclusive. Replacing its child in place changes a
    distinct root's observation. Allocating a new child preserves it. -/
def fresh : Heap := [some (bit 0 1), none, some (bit 1 1), some (wrap none 2)]
def bad := (heap 0 2 none).set 0 (some (bit 1 2))

theorem freshBalanced :
    Ledger (history 0 ++ [(.node "Bit" 1, []), (.node "Wrap" 0, [⟨reuse,.ptr 2⟩])])
      fresh [.ptr 3,.ptr 0] := by
  refine ⟨rfl,?_,?_⟩
  · intro i b e
    match i with
    | 0 | 2 | 3 =>
      change some _ = some b at e
      cases e
      exact ⟨rfl,by simp [count,bit,wrap],by simp [vals,bit,wrap]⟩
    | 1 => contradiction
    | _+4 => simp [cell,fresh] at e
  · intro i
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | n+4 => simp [rc,cell,fresh,incoming,edges,fields,vals,bit,wrap]

theorem uniqueParentInsufficient :
    Ledger (history 0) (heap 0 2 none) [.ptr 1,.ptr 0] ∧
    incoming (heap 0 2 none) [.ptr 1,.ptr 0] 1 = 1 ∧
    incoming (heap 0 2 none) [.ptr 1,.ptr 0] 0 = 2 ∧
    Ledger (history 1) bad [.ptr 1,.ptr 0] ∧
    Reads fresh (.ptr 3) (dataWrap 1) ∧ Reads bad (.ptr 1) (dataWrap 1) ∧
    Reads fresh (.ptr 0) (dataBit 0) ∧ Reads bad (.ptr 0) (dataBit 1) ∧
    ¬ ∃ d, Reads fresh (.ptr 0) d ∧ Reads bad (.ptr 0) d := by
  have left : Reads fresh (.ptr 0) (dataBit 0) := .node (b := bit 0 1) rfl rfl .nil
  have right : Reads bad (.ptr 0) (dataBit 1) := readBit 1 2 none
  have value : Reads fresh (.ptr 2) (dataBit 1) := .node (b := bit 1 1) rfl rfl .nil
  refine ⟨(balanced 0).1,rfl,rfl,(balanced 1).1,
    .node (b := wrap none 2) rfl rfl (.cons value .nil),readWrap 1 2 none,left,right,?_⟩
  rintro ⟨_,a,b⟩
  cases (left.unique a).trans (right.unique b).symm

/-- One physical incoming edge is not enough when a shared ancestor
    supplies two paths. The observer keeps one of the two parent roots. -/
def indirect := (heap 0 1 (some 2)).set 0 (some (bit 1 1))

theorem singleEdgeInsufficient :
    Ledger (history 0) (heap 0 1 (some 2)) [.ptr 1,.ptr 1] ∧
    incoming (heap 0 1 (some 2)) [.ptr 1,.ptr 1] 0 = 1 ∧
    incoming (heap 0 1 (some 2)) [.ptr 1,.ptr 1] 1 = 2 ∧
    Ledger (history 1) indirect [.ptr 1,.ptr 1] ∧
    ¬ ∃ d, Reads (heap 0 1 (some 2)) (.ptr 1) d ∧ Reads indirect (.ptr 1) d := by
  refine ⟨(balanced 0).2,rfl,rfl,(balanced 1).2,?_⟩
  rintro ⟨_,a,b⟩
  cases ((readWrap 0 1 (some 2)).unique a).trans ((readWrap 1 1 (some 2)).unique b).symm

#print axioms freshBalanced
#print axioms uniqueParentInsufficient
#print axioms singleEdgeInsufficient
end Yuta.Memory.ReuseLimits
