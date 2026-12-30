import DirectAfter
import StaticReleaseTests

namespace DirectAfter.Tests
open UK2 OneContext Param Yuta.Memory Arena Arena.Pop Arena.OriginDrop
open Generate.Tests Arena.Flow.Tests ReadSub.Tests StockRoute.Tests BindingRelease.Tests
open BindingFlow

-- A use mask cannot recover the dependency of the returned shell.
theorem maskInsufficient :
    ¬ ∃ f : ReadSub.Mask → Bool, ∀ z : Tree, f z.reads = (ReadSub.need z).ask true 0 := by
  rintro ⟨f,h⟩
  let a := Tree.node "Bit" 0 [] .nil
  let b := Tree.node "Bit" 1 [] .nil
  let y := Tree.dispatch "Bit" (.var 0) (.cons [] [] b (.cons [] [] a .nil))
  have same : y.reads = (Tree.var 0).reads := by
    funext i
    simp [y,a,b,Tree.reads,Methods.reads,Trees.reads]
  have e := h y
  rw [same,h] at e
  contradiction

-- Even the full ReadSub summary does not determine the old birth guarantee.
theorem needInsufficient :
    ¬ ∃ f : ReadSub.Need → Bool, ∀ z : Tree, f (ReadSub.need z) = birth.eval z := by
  rintro ⟨f,h⟩
  let a := Tree.node "Bit" 0 [] .nil
  let b := Tree.node "Bit" 1 [] .nil
  let y := Tree.dispatch "Bit" b (.cons [] [] b (.cons [] [] a .nil))
  have same : ReadSub.need y = ReadSub.need a := rfl
  have e := h y
  rw [same,h] at e
  contradiction

-- Check the source examples with the actual checker, including an open input.
#guard Id.run do
  let some k := bitD | return false
  let some x := secondAt k (.var 0) bit | return false
  let some y := secondAt k (invert (.var 0)) bit | return false
  let some a := BindingFlow.compile k off bit | return false
  let some b := BindingFlow.compile k (invert (.intro "Bit" 1 [])) bit | return false
  return x.schedule.uses 0 && y.schedule.uses 0 && x.ask true 0 && !(y.ask true 0) && a.fresh && !b.fresh

def trial (rhs : Expr) (binder : Binder) (q : Produced) (o : Opens q) := do
  let k ← bitD
  let x ← BindingFlow.compile k off bit
  let y ← secondAt k rhs binder.ty
  let first ← BindingRelease.evaluate x [] [] [] ⟨0,[]⟩ 2048
  let [v] := first.stack | none
  let r := [some (Slot.mk reuse v.val)]
  let bs := (StockRoute.program x.code [] []).blocks
  let second ← BindingRelease.evaluate y r bs [] first.store 2048
  let [w] := second.stack | none
  let bs' := (StockRoute.program y.code r bs).blocks
  let g := [binder,⟨reuse,bit⟩]
  let p := DirectAfter.generate g q o [y,x] (some ⟨binder.mode,w.val⟩::r) bs' []
  let (post,[⟨_,.ptr j⟩]) ← p.run [w.val,v.val] second.store 2048 | none
  return (p.actions.now,p.actions.later,j,post.rows.map Prod.fst)

#guard trial StaticRelease.Tests.ignore ⟨linear,closureTy⟩ call0 call0_ok ==
  some (some 0,[1],2,[2])
#guard trial StockRoute.Tests.capture ⟨linear,closureTy⟩ call0 call0_ok ==
  some (some 0,[],0,[0])
#guard trial (.lam .many .index A off) ⟨reuse,.pi .many .index A bit⟩ call0 call0_ok ==
  some (none,[0,1],2,[2])
#guard trial wrap ⟨linear,pairTy⟩ (split0 reuse reuse (binding.var 1))
    (split0_ok _ _ _) == some (some 0,[],0,[0])

#print axioms BindingFlow.result
#print axioms headClaim
#print axioms maskInsufficient
#print axioms needInsufficient
end DirectAfter.Tests
