import PhysicalSub
import SharedHeapTests

namespace PhysicalSub.Tests
open UK2 Yuta.Memory Arena.Pop SharedHeap.Tests
def pair : Machine Bool := ⟨base,fun _ => ([⟨reuse,.ptr 2⟩],
  [.load 0,.split linear linear,.pack linear linear,.drop 1])⟩

def both (p q : Nat) (w : List Bool) : Bool := Id.run do
  let some m := execute blocks pair (w.map fun j => .next j (if j then p else q)) | return false
  return [false,true].all fun j => Id.run do
    let ([⟨_,.ptr i⟩],[]) := m.ctrl j | return false
    let some (.pair,[⟨_,.ptr 0⟩,⟨_,.ptr 1⟩]) := Arena.Pop.get m.mem.rows i | return false
    return i == (if j then p else q)

#guard (shuffles 4 4).all fun w => both 800 5 w && both 5 800 w && !(both 5 5 w)
#guard (execute blocks pair [.drop 3,.drop 3]).isNone
#guard (execute blocks pair [.drop 2,.next false 0,.next false 0]).isNone

def init : Machine Bool := ⟨blank,fun j => ([],[.intro "Bit" j.toNat [],.bind reuse,.drop 0,.intro "Bit" j.toNat []])⟩
def tag (m : Machine Bool) (j : Bool) : Option Nat := do
  let ([⟨_,.ptr i⟩],[]) := m.ctrl j | none
  let (.node _ n,_) ← Arena.Pop.get m.mem.rows i | none
  return n

#guard Id.run do
  let some m := execute blocks init [.next false 90,.next false 0,.next false 0,.drop 90,
    .next true 90,.next false 3,.next true 0,.next true 0,.drop 90,.next true 90] | return false
  return tag m false == some 0 && tag m true == some 1 && m.mem.rows.length == 2

open Generate.Tests Arena.Flow.Tests
def loop (bs : Bool → Blocks) (m : Machine Bool) : Nat → Option (Machine Bool)
  | 0 => none
  | n+1 => do
    if (m.ctrl false).2.isEmpty && (m.ctrl true).2.isEmpty then return m
    let j := n % 2 == 0
    let k := if (m.ctrl j).2.isEmpty then !j else j
    let t ← advance bs m (.next k (3*n+100))
    loop bs t n

def runBoth (n : Nat) : Bool := Id.run do
  let some k := mixedK | return false
  let some x := Fused.compile k (foldN n) nty | return false
  let some y := Fused.compile k flipBit bit | return false
  let ps := fun j : Bool => if j then y.program else x.program
  let some m := loop (fun j => (ps j).blocks) ⟨blank,fun j => ([],(ps j).entry)⟩ 4096 | return false
  return tag m false == some 0 && tag m true == some 1

#guard [0,1,5,16].all runBoth

open Yuta.Memory.Model
-- An actual Allowed trace can map BOTH births to one address.
def src (_ : Unit) : Config := ⟨[],[],[.intro "Bit" 0 [],.bind reuse,.drop 0,.intro "Bit" 1 []]⟩
theorem sameCell (p : Nat) :
    ∃ E, Allowed (fun _ => []) (fun _ _ => p) src (Has blank)
      [.next () p,.next () 0,.next () 0,.drop p,.next () p] E := by
  refine ⟨_,.run (.new (args := []) .intro rfl (by simp)) (fun _ => ⟨rfl,by simp [Has,blank,Arena.Pop.get]⟩)
    (.run (.bind rfl) (by intro h; contradiction)
    (.run (.drop (pre := []) (.inl rfl)) (by intro h; contradiction)
    (.release (.inr (.inr (.inl ⟨rfl,rfl⟩))) ?_
    (.run (.new (args := []) .intro rfl (by simp)) (fun _ => ⟨rfl,fun h => h.1 rfl⟩) .nil))))⟩
  intro j i v
  have none : ∀ a xs n, Arena.Flow.ReadsAt a xs n → xs = [] → False := by
    intro a xs n h
    induction h with
    | root mem => intro e; simp [e,vals] at mem
    | field _ _ _ ih => exact ih
  exact (none _ _ _ v rfl).elim

#print axioms PhysicalSub.Tests.sameCell

-- The allocator can see occupancy but not reachability. Breaking Absent
-- changes a child behind an unchanged parent, without a failed lookup.
def stale : Machine Bool := ⟨base,fun j => if j then ([],[.intro "Bit" 1 []])
  else ([⟨reuse,.ptr 2⟩],[.load 0,.split linear linear])⟩
def child (xs : List (Action Bool)) : Option Nat := do
  let m ← execute blocks stale (xs ++ [.next false 0,.next false 0])
  let (⟨_,.ptr i⟩::_,[]) := m.ctrl false | none
  let (.node _ n,_) ← Arena.Pop.get m.mem.rows i | none
  return n

#guard child [] == some 0
#guard child [.drop 0] == none
#guard child [.drop 0,.next true 0] == some 1
end PhysicalSub.Tests
