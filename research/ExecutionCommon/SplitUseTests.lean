import SplitUse
import BindingFlowTests

namespace SplitUse.Tests
open UK2 UK3 OneContext Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests DirectResult
open ResultSub (supp)

-- Both arguments share one context. Check the local Via.seq against the
-- complete successful visit and the earlier generator. Rechecking is
-- only for the independent test oracle.
def probe (d : Surface.Kernel) (b c : YutaUsage.Grant) := Id.run do
  if h : d.module.items.all (·.body.isSome) then
    let tab := d.log.tabled
    let ctx := Fused.prepare (src := target) tab d.module.items d.module.built
      (List.all_eq_true.mp h)
    let ok := tab.table.2.ready
    let .yes X _ l j := (OneContext.walk ok ctx.known (d.entry bit)).sorted ok ctx.known.formed | return none
    let xb := Binder.mk reuse X.out
    let .isTrue _ := asksR ok ctx.known.formed xb ⟨l,j⟩ | return none
    let n := ctx.known.bind ok xb ⟨l,j⟩
    let ty := Expr.pi .once b bit (.pi .once c bit bit)
    let .yes F _ k q := (OneContext.walk ok n (d.writeAt 1 ty)).sorted ok n.formed | return none
    let fb := Binder.mk linear F.out
    let .isTrue _ := asksR ok n.formed fb ⟨k,q⟩ | return none
    let nn := n.bind ok fb ⟨k,q⟩
    let env := (ctx.env.bind target xb).bind target fb
    let f := Expr.app (.var 0) (.var 1)
    let x := d.writeAt 2 (invert (.var 1))
    let t := Expr.app f x
    -- Independently run the original checker as a test oracle only.
    let .yes vf := WalkWith.walkBoth ok nn f | return none
    let .yes vx := WalkWith.walkBoth ok nn x | return none
    let .yes parent := WalkWith.walkBoth ok nn t | return none
    let .yes old := ViaReturn.check target tab nn env t (d.writeAt 2 bit) | return none
    let g := direct (derive parent env)
    let left := direct (derive vf env)
    let right := direct (derive vx env)
    let some p := (g.use true).run | return none
    let some q := (SplitUse.app left.out c (left.use true) (right.use c.consumes)).run
      | return none
    let y := old.term.gen id
    for i in [0,1] do
      if supp p.1 i != full Frag.uses y i then return none
      if supp p.1 i && supp p.2 i then return none
      for ch in [0,1] do
        if (total p i).get ch != (old.usage.den i).get ch then return none
        if (p.1 i).get ch != (q.1 i).get ch then return none
        if (p.2 i).get ch != (q.2 i).get ch then return none
    -- Bind the checked application to one name. Its expansion reads
    -- the function and x, while the result may retain just x.
    let placed := nn.put (m := linear) (x := (((scope d.module.items).bind xb).bind fb).at_ t)
      (parent.good.eq ▸ parent.good.typed) (a := parent.good.ty) parent.good.formed
    let env' := env.put linear (parent.resume (.emit target env))
    let .yes body := WalkWith.walkBoth ok placed (.var 0) | return none
    let some answer := ((derive body env').use true).run | return none
    let expanded := answer (Usage.replaceTop old.usage.den)
    for i in [0,1] do
      if supp expanded.1 i != supp p.1 i || supp expanded.2 i != supp p.2 i then return none
    return some (supp p.1 1,supp p.2 1)
  else return none

#guard bitD.any fun d => probe d linear .index == some (true,false) &&
  probe d .index linear == some (false,true)
#guard bitD.any fun d => modes.all fun m =>
  m == .copied || ((probe d m .index).isSome && (probe d .index m).isSome)

-- One shared input retained on one side and dropped on the other.
def kept : SplitUse.Pair := (delta 0,UK3.zero)
def dropped : SplitUse.Pair := (UK3.zero,delta 0)
#guard Id.run do
  let p := SplitUse.merge kept dropped
  return (p.1 0).get 1 == .many && (p.2 0).get 1 == .none

#guard modes.all fun b => Id.run do
  let p := applyPair (.var 1) b kept kept
  return supp p.1 0 == b.live && supp p.2 0 == !b.live

-- Forwarding a split already made on names would retain both inputs.
#guard Id.run do
  let p := cut (supp (delta 0)) (SplitUse.expand (delta 0))
  return supp p.1 0 && !supp p.1 1 && !supp p.2 0 && supp p.2 1
#guard Id.run do
  let p := cut (supp (delta 0)) (delta 0)
  return supp (SplitUse.expand p.1) 0 && supp (SplitUse.expand p.1) 1

#guard (SplitUse.app (.var 0) linear
    (Via.impossible (p := fun _ => False) (by simp))
    (Via.done (x := total kept) kept rfl)).run.isNone
end SplitUse.Tests
