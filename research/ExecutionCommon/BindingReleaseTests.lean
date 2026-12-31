import BindingRelease
import StockRouteTests

namespace BindingRelease.Tests
open UK2 UK3 OneContext Param Yuta.Memory Arena Arena.Pop Arena.OriginDrop
open Generate.Tests Arena.Flow.Tests ReadSub.Tests StockRoute.Tests

def secondAt (d : Surface.Kernel) (t ty : Expr) : Option BindingFlow.Produced := do
  if h : d.module.items.all (·.body.isSome) then
    let tab := d.log.tabled
    let ctx := Fused.prepare (src := BindingFlow.target) tab d.module.items d.module.built
      (List.all_eq_true.mp h)
    let ok := tab.table.2.ready
    match (OneContext.walk ok ctx.known (d.entry bit)).sorted ok ctx.known.formed with
    | .no _ => none
    | .yes ty' _ l j =>
      let b := Binder.mk reuse ty'.out
      match asksR ok ctx.known.formed b ⟨l,j⟩, Via.existsR (ty'.use false) with
      | .isTrue _,.isTrue _ =>
        checkAt tab ⟨ctx.known.bind ok b ⟨l,j⟩,WalkWith.Bindings.bind BindingFlow.target ctx.env b⟩
          (d.writeAt 1 t) (d.writeAt 1 ty)
      | _,_ => none
  else none

-- No ownership, alias, fresh, or address parameters.
def trial (rhs : Expr) (binder : Binder) (body ty : Expr) := do
  let d ← bitD
  let x ← BindingFlow.compile d off bit
  let y ← secondAt d rhs binder.ty
  let q ← ReadSub.build d [⟨reuse,bit⟩,binder] body ty
  let first ← BindingRelease.evaluate x [] [] [] ⟨0,[]⟩ 2048
  let [v] := first.stack | none
  let r := [some (Slot.mk reuse v.val)]
  let bs := (StockRoute.program x.code [] []).blocks
  let second ← BindingRelease.evaluate y r bs [] first.store 2048
  let [w] := second.stack | none
  let bs' := (StockRoute.program y.code r bs).blocks
  let scope := [y,x]
  let loc := locations [w.val,v.val]
  let p := generate q scope (some ⟨binder.mode,w.val⟩::r) bs' []
  let result ← p.run loc second.store 2048
  let [⟨_,.ptr j⟩] := result.stack | none
  let cell ← Pop.get result.store.rows j
  return ((issued scope).map loc,p.ids.map loc,j,cell.2.map Slot.val,result.store.rows.map Prod.fst)

def scenario (rhs body : Expr) := trial rhs ⟨reuse,bit⟩ body bit

#guard scenario (.var 0) (.var 0) == some ([0],[],0,[],[0])
#guard scenario off (.var 0) == some ([1,0],[0],1,[],[1])
#guard scenario (.var 0) (invert (.var 0)) == some ([0],[0],1,[],[1])
#guard scenario off (invert (.var 0)) == some ([1,0],[1,0],2,[],[2])
#guard trial wrap ⟨linear,pairTy⟩ unpack bit == some ([1,0],[1],0,[],[0])
#guard trial wrap ⟨linear,pairTy⟩ (.var 0) pairTy ==
  some ([1,0],[],1,[.ptr 0,.ptr 0],[1,0])
#guard trial StockRoute.Tests.capture ⟨linear,closureTy⟩ applyY bit == some ([1,0],[1],0,[],[0])
#guard scenario off (.var 1) == some ([1,0],[1],0,[],[0])
#guard scenario (.var 0) off == some ([0],[0],1,[],[1])
#guard scenario (.var 1) off == none
#guard scenario (invert (.var 0)) off == some ([0],[0],2,[],[2,1])
end BindingRelease.Tests
