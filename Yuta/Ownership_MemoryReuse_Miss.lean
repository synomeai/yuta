import Yuta.Ownership_MemoryReuse_Detect

/-! A VM-level missed fusion. A nested match consumes the first field
    before the outer slot is rebuilt with just the second field.
    Free-list reuse is still possible. The counterexample concerns detect. -/
namespace Yuta.Memory.Sized.VMMiss
open Model

def leaf (j : Nat) : Box := ⟨.node "Bit" j,[],none⟩
def outer : Box := ⟨.node "Wrap" 0,[⟨linear,.ptr 1⟩,⟨linear,.ptr 0⟩],none⟩
def inner : Box := ⟨.node "Wrap" 1,[⟨linear,.ptr 0⟩],none⟩
def blocks : List (List Op) :=
  [[.elim "Bit" [(1,0),(1,0)]],[.intro "Wrap" 1 [linear]]]
def tail : List Op := [.elim "Wrap" [(0,2),(1,1)]]
def prog : Program :=
  ⟨[.intro "Bit" 1 [],.intro "Bit" 0 [],.intro "Wrap" 0 [linear,linear]] ++ tail,blocks⟩
def start := ((emptyPool.push (leaf 1)).push (leaf 0)).push outer
def atMatch : RState := .active ⟨blocks,tail,[⟨linear,.ptr 2⟩],start,[]⟩
def rebuilt := (start.set 1 none).renew 2 inner
def after : RState := .active ⟨blocks,[],[⟨linear,.ptr 3⟩],rebuilt,[]⟩

theorem missed :
    run 3 (Yuta.Memory.init prog) = atMatch.view ∧
    incoming start.view [.ptr 2] 2 = 1 ∧
    cell start.view 2 = some outer ∧ outer.refs = none ∧
    inner.fields.length ≤ capacityAt 2 start.bins ∧
    detect atMatch = none ∧
    start.bins[2]? = some ⟨2,some (2,outer)⟩ ∧
    rebuilt.bins[2]? = some ⟨2,some (3,inner)⟩ ∧
    rebuilt.bins.length = start.bins.length ∧
    (∀ n, (optimized after n).view = run (6+n) (Yuta.Memory.init prog)) ∧
    Reads rebuilt.view (.ptr 3) (.node "Wrap" 1 [.node "Bit" 1 []]) := by
  refine ⟨rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro n
    rw [optimized_eq,Model.run_add]
    rfl
  · exact .node (b := inner) rfl rfl (.cons (.node (b := leaf 1) rfl rfl .nil) .nil)

#print axioms missed
end Yuta.Memory.Sized.VMMiss
