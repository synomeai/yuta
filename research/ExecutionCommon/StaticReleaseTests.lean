import StaticRelease
import BindingReleaseTests

namespace StaticRelease.Tests
open BindingRelease.Tests
open BindingRelease (locations issued)
open UK2 UK3 OneContext Param Yuta.Memory Arena Arena.Pop Arena.OriginDrop
open Generate.Tests Arena.Flow.Tests ReadSub.Tests StockRoute.Tests

def trial (rhs : Expr) (binder : Binder) (body ty : Expr) (rest : Stack := [⟨linear,.unit⟩]) (fuel := 2048) := do
  let d ← bitD
  let x ← BindingFlow.compile d off bit
  let y ← secondAt d rhs binder.ty
  let q ← StaticRelease.build d [⟨reuse,bit⟩,binder] body ty
  let first ← BindingRelease.evaluate x [] [] [] ⟨0,[]⟩ 2048
  let [v] := first.stack | none
  let r := [some (Slot.mk reuse v.val)]
  let bs := (StockRoute.program x.code [] []).blocks
  let second ← BindingRelease.evaluate y r bs [] first.store 2048
  let [w] := second.stack | none
  let bs' := (StockRoute.program y.code r bs).blocks
  let scope := [y,x]
  let loc := locations [w.val,v.val]
  let p := auto [binder,⟨reuse,bit⟩] q scope (some ⟨binder.mode,w.val⟩::r) bs' rest
  let (post,⟨_,.ptr j⟩::tail) ← p.run [w.val,v.val] second.store fuel | none
  let cell ← Pop.get post.rows j
  return (q.head,p.actions.now.map loc,p.actions.later.map loc,
    post.rows.map Prod.fst,j,cell.2.map Slot.val,tail.length)

def scenario (rhs body : Expr) := trial rhs ⟨reuse,bit⟩ body bit
def ignore := Expr.lam .once .index A off
#guard trial ignore ⟨linear,closureTy⟩ applyY bit ==
  some (.opens 0,some 1,[0],[2],2,[],1)
#guard trial StockRoute.Tests.capture ⟨linear,closureTy⟩ applyY bit ==
  some (.opens 0,some 1,[],[0],0,[],1)
#guard trial wrap ⟨linear,pairTy⟩ unpack bit ==
  some (.other,none,[1],[0],0,[],1)
#guard scenario off (invert (.var 0)) ==
  some (.other,none,[1,0],[2],2,[],1)
#guard scenario (.var 0) (.var 0) ==
  some (.variableAt 0,none,[],[0],0,[],1)
#guard trial wrap ⟨linear,pairTy⟩ (.var 0) pairTy ==
  some (.variableAt 0,none,[],[1,0],1,[.ptr 0,.ptr 0],1)
#guard trial off ⟨reuse,bit⟩ (.app (.lam .once .index A off) U) bit ==
  some (.other,none,[1,0],[2],2,[],1)
#guard scenario off ReadSub.Tests.choose ==
  some (.other,none,[1],[0],0,[],1)
def nestedTy := Expr.sigma linear reuse closureTy bit
def nested := Expr.pack nestedTy ignore (.var 0)
def takeFn := Expr.split (.var 0) closureTy (.var 1)
#guard trial nested ⟨linear,nestedTy⟩ takeFn closureTy ==
  some (.opens 0,some 2,[],[1,0],1,[],1)
#guard trial ignore ⟨linear,closureTy⟩ applyY bit [] ==
  some (.opens 0,some 1,[0],[2],2,[],0)
#guard (trial ignore ⟨linear,closureTy⟩ applyY bit [] 1).isNone
#guard (trial ignore ⟨linear,closureTy⟩ applyY bit [] 2).isNone
#guard (trial ignore ⟨linear,closureTy⟩ off bit).isNone
#guard trial (.lam .many .index A off) ⟨reuse,.pi .many .index A bit⟩ applyY bit ==
  some (.other,none,[1,0],[2],2,[],1)
end StaticRelease.Tests
