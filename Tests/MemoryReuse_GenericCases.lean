import Yuta.Ownership_MemoryReuse_RecycleVM

/-! VM regression programs. These exercise the ordinary instruction decoder.
    The first five spell out elimination blocks to control adjacency.
    The last uses the actual fragment compiler, including curried methods.
    No claim is made that these hand-built fragments passed surface typing. -/
namespace Yuta.Memory.Recycling.Cases
open Model

def tag (k : String) (i : Nat) := Op.intro k i []

/-- Mark a cons node without replacing either child. -/
def list : Program :=
  ⟨[tag "List" 0,tag "Bit" 1,.intro "List" 1 [linear,linear],
    .elim "List" [(1,0),(0,2),(1,2)]],
    [[.intro "List" 2 [linear,linear]],[]]⟩

/-- Exchange the children of a binary branch. -/
def tree : Program :=
  ⟨[tag "Tree" 0,tag "Tree" 1,.intro "Tree" 2 [linear,linear],
    .elim "Tree" [(1,0),(1,0),(0,2)]],
    [[.swap,.intro "Tree" 2 [linear,linear]],[]]⟩

/-- Move the back list to the front position, preserving the counter. -/
def queue : Program :=
  ⟨[tag "Count" 0,tag "List" 0,tag "List" 0,.intro "Queue" 0 [linear,linear,linear],
    .elim "Queue" [(0,3)]],
    [[.swap,.intro "Queue" 1 [linear,linear,linear]]]⟩

/-- The extra field is already on the caller stack. Capacity one cannot
    hold the replacement constructor with two live fields. -/
def growing : Program :=
  ⟨[tag "Bit" 0,tag "Bit" 1,.intro "Choice" 0 [linear],.elim "Choice" [(0,1)]],
    [[.intro "Choice" 1 [linear,linear]]]⟩

/-- The index and the copied type occupy no runtime field slots. -/
def erased : Program :=
  ⟨[tag "Bit" 1,.intro "Indexed" 0 [.index,linear],.elim "Indexed" [(0,1)]],
    [[.intro "Indexed" 1 [linear,.copied,.index]]]⟩

def nilList := Frag.make (tag "List" 0) []
def cons (v tail : Frag) := Frag.make (.intro "List" 1 [linear,linear]) [v,tail]
def dispatched : Program :=
  (Frag.dispatch "List" (cons (.make (tag "Bit" 1) []) nilList)
    [⟨[],[],nilList⟩,
     ⟨[linear,linear],[false,false],.fn linear (.fn linear (cons (.var 1) (.var 0)))⟩]).program

def box (k : String) (j : Nat) (ptrs : List Nat := []) : Option Box :=
  some ⟨.node k j,ptrs.map (fun i => ⟨linear,.ptr i⟩),none⟩

def result (p : Program) (n : Nat) (h : Heap) (i : Nat) :=
  run n (Yuta.Memory.init p) = .done h (.ptr i)

theorem directRuns :
    result list 6 [box "List" 0,box "Bit" 1,none,box "List" 2 [1,0]] 3 ∧
    result tree 7 [box "Tree" 0,box "Tree" 1,none,box "Tree" 2 [0,1]] 3 ∧
    result queue 8 [box "Count" 0,box "List" 0,box "List" 0,none,box "Queue" 1 [1,2,0]] 4 ∧
    result growing 6 [box "Bit" 0,box "Bit" 1,none,box "Choice" 1 [1,0]] 3 ∧
    result erased 5 [box "Bit" 1,none,box "Indexed" 1 [0]] 2 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩


def output : Heap := [box "List" 0,box "Bit" 1,none,none,none,box "List" 1 [1,0]]

theorem compilerRun : result dispatched 28 output 5 ∧
    Reads output (.ptr 5) (.node "List" 1 [.node "Bit" 1 [],.node "List" 0 []]) := by
  refine ⟨rfl,?_⟩
  exact .node (b := ⟨.node "List" 1,[⟨linear,.ptr 1⟩,⟨linear,.ptr 0⟩],none⟩) rfl rfl
    (.cons (.node (b := ⟨.node "Bit" 1,[],none⟩) rfl rfl .nil)
      (.cons (.node (b := ⟨.node "List" 0,[],none⟩) rfl rfl .nil) .nil))

#print axioms directRuns
#print axioms compilerRun
end Yuta.Memory.Recycling.Cases
