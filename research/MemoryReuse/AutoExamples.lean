import research.MemoryReuse.Detect
import research.MemoryReuse.GenericCases
import research.MemoryReuse.ReuseExample

namespace Yuta.Memory.Sized.Tests
open Recycling.Cases

def candidate (p : Program) (n : Nat) :=
  (detect (optimized (init p) n)).map fun a => (a.cost,a.index,a.need,a.capacity)

def stats (p : Program) (n : Nat) :=
  match optimized (init p) n with
  | .done h _ => some (h.next,h.bins.length,h.bins.map Bin.capacity)
  | _ => none

def hits (p : Program) (n : Nat) :=
  (List.range n).filterMap fun k => (candidate p k).map (k,·)

-- (reference step, span, consumed handle, live fields, physical capacity)
#guard hits list 6 == [(3,2,2,2,2)]
#guard hits tree 7 == [(3,3,2,2,2)]
#guard hits queue 8 == [(4,3,3,3,3)]
#guard hits growing 6 == []
#guard hits erased 5 == [(2,2,1,1,1)]
#guard hits dispatched 28 == [(3,2,2,0,2),(7,4,3,1,2),(15,4,4,2,2)]
#guard hits Recycling.Example.prog 12 == [(3,4,2,2,2)]
#guard hits Recycling.Example.twice 20 == [(3,4,2,2,2),(11,4,3,2,2)]
#guard stats list 6 == some (4,3,[0,0,2])
#guard stats tree 7 == some (4,3,[0,0,2])
#guard stats queue 8 == some (5,4,[0,0,0,3])
#guard stats growing 6 == some (4,4,[0,0,1,2])
#guard stats erased 5 == some (3,2,[0,1])
#guard stats dispatched 28 == some (6,3,[0,0,2])

theorem listRead :
    observation (optimized (init dispatched) 28).view
      (.node "List" 1 [.node "Bit" 1 [],.node "List" 0 []]) := by
  rw [optimized_eq]
  exact ⟨_,_,compilerRun.1,compilerRun.2⟩

open Yuta.Term Yuta.Admission FundamentalLimits
def flipBit := Expr.elim "Bit" [[],[]] (.lam .many .index bit bit)
  [.intro "Bit" 1 [],.intro "Bit" 0 []] (.intro "Bit" 0 [])
def check : Bool :=
  match dataR (D := empty.fams) _root_.Yuta.Typing.Declared.nil decl [] with
  | .isFalse _ => false
  | .isTrue ok =>
    let d : Surface.Kernel := {
      fams := bits, log := .push .nil _ _ ok, module := .empty,
      needs := ({} : Std.HashMap String Surface.Needs).insert "Bit" {name := "Bit"} }
    d.accepts flipBit bit && source d flipBit == flipBit
#guard check

def lit (j : Nat) := Frag.make (.intro "Bit" j []) []
def bitProgram := (Frag.dispatch "Bit" (lit 0) [⟨[],[],lit 1⟩,⟨[],[],lit 0⟩]).program

theorem compiled : Compiles bits.sig flipBit bitProgram := by
  have found : (_root_.Yuta.Typing.flat bits.sig).sig.find "Bit" = some decl := rfl
  have erase (j : Nat) (e : decl.shape.rows[j]? = some ⟨[],[]⟩) :
      Erase (_root_.Yuta.Typing.flat bits.sig) [] (.intro "Bit" j []) (lit j) :=
    .intro found e .nil
  exact ⟨_,.elim found rfl rfl (erase 0 rfl)
    (.cons (erase 1 rfl) (.cons (erase 0 rfl) .empty)),rfl⟩

#guard hits bitProgram 4 == [(1,2,0,0,0)]
#guard stats bitProgram 4 == some (2,1,[0])
theorem bitRead :
    observation (optimized (init bitProgram) 4).view (.node "Bit" 1 []) := by
  rw [optimized_eq]
  exact ⟨[none,some ⟨.node "Bit" 1,[],none⟩],.ptr 1,rfl,
    .node (b := ⟨.node "Bit" 1,[],none⟩) rfl rfl .nil⟩
#print axioms compiled
#print axioms bitRead
#print axioms listRead
end Yuta.Memory.Sized.Tests

namespace Yuta.Memory.Sized.Tests
open Model

-- A slot can have count 1 while marked for sharing. The fused path
-- requires exclusive ownership and must decline both counts 1 and 2.
def sharedPair (refs : Nat) : RState :=
  let box : Box := ⟨.pair,[⟨linear,.unit⟩,⟨linear,.unit⟩],some refs⟩
  let data := emptyPool.push box
  .active ⟨[],Recycling.swapCode [],[⟨linear,.ptr 0⟩],data,[]⟩
#guard (detect (sharedPair 1)).isNone
#guard (detect (sharedPair 2)).isNone

def small : Bin := ⟨1,none⟩
def big : Bin := ⟨3,none⟩
def live : Bin := ⟨8,some (0,⟨.node "Other" 1,[],none⟩)⟩
def payload := Recycling.swapBox .unit .unit
#guard place 1 payload [live,small,big,big] == [live,small,⟨3,some (1,payload)⟩,big]
#guard place 1 payload [live,small] == [live,small,⟨2,some (1,payload)⟩]

-- The reference VM charges both instructions. With a short budget only
-- the elimination has happened and the replacement is not yet visible.
#guard match optimized (init bitProgram) 2 with
  | .active f => f.heap.next == 1 && f.heap.get 0 == some none
  | _ => false
#guard match optimized (init bitProgram) 3 with
  | .active f => f.heap.next == 2 && f.heap.get 0 == some none &&
      f.heap.get 1 == some (some ⟨.node "Bit" 1,[],none⟩)
  | _ => false
end Yuta.Memory.Sized.Tests
