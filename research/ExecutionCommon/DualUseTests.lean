import DualUse
import BindingFlowTests

namespace DualUse.Tests
-- The same checked expression in two different function contexts.
-- Compare every sparse entry, including both channels and both live settings.
open UK2 OneContext Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests DirectResult
def rows : Sparse → List (Nat × YutaUsage.Q × YutaUsage.Q)
  | .none => []
  | .some i c tail => (i,c.get 0,c.get 1) :: rows tail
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
    let hf := Param.headR ok nn.formed vf.good.ans
    let pair := checkedApp ok nn.formed rfl (ofVisit vf env) (ofVisit vx env) hf
    let .yes o := ViaReturn.check target tab nn env t (d.writeAt 2 bit) | return none
    let .yes v := WalkWith.walkBoth ok nn t | return none
    let y := o.term.gen id
    let costs := [false,true].map fun live => (v.good.use live).run.map rows
    let some (bill,r) := (pair true).run | return none
    if rows bill != rows o.usage then return none
    if !([0,1].all fun i => ResultSub.supp r i == full Frag.uses y i) then return none
    if ((pair false).run.map fun z => rows z.1) != (v.good.use false).run.map rows then return none
    return some (v.good.out,v.good.ty,costs,ResultSub.supp r 1)
  else return none
#guard bitD.any fun d => Id.run do
  let some (t,a,u,r) := probe d linear .index | return false
  let some (s,b,v,q) := probe d .index linear | return false
  return t == s && a == b && u == v && r && !q


-- An unused argument with weight many is charged before placement.
-- The placed expression does not read it. Also try under a lambda:
-- using the sparse bill as the capture mask would retain an extra slot.
def unused (d : Surface.Kernel) (wrap : Bool) := Id.run do
  if h : d.module.items.all (·.body.isSome) then
    let tab := d.log.tabled
    let ctx := Fused.prepare (src := target) tab d.module.items d.module.built
      (List.all_eq_true.mp h)
    let ok := tab.table.2.ready
    let .yes X _ l j := (OneContext.walk ok ctx.known (d.entry bit)).sorted ok ctx.known.formed | return none
    let xb := Binder.mk reuse X.out
    let .isTrue _ := asksR ok ctx.known.formed xb ⟨l,j⟩ | return none
    let n := ctx.known.bind ok xb ⟨l,j⟩
    let env := ctx.env.bind target xb
    let body := Expr.app (.lam .once reuse bit (.intro "Bit" 0 [])) (.var (if wrap then 1 else 0))
    let t := if wrap then Expr.lam .once .index bit body else body
    let ty := if wrap then Expr.pi .once .index bit bit else bit
    let .yes o := ViaReturn.check target tab n env (d.writeAt 1 t) (d.writeAt 1 ty) | return none
    let y := o.term.gen id
    return some ((o.usage.den 0).get 1,y.1.uses 0,full Frag.uses y 0)
  else return none

#guard bitD.any fun d => [false,true].all fun wrap =>
  unused d wrap == some (.many,false,false)

-- Bit is a value, not a type. The copied mode is tested on the
-- arithmetic below, not counted as a successful Bit application.
#guard bitD.any fun d => modes.all fun m =>
  m == .copied || ((probe d m .index).isSome && (probe d .index m).isSome)

open UK3 ResultSub
def one : Both (M1.Total.yields (Sparse.one 0).den) :=
  Via.done (Sparse.one 0,unitUses (fun i => i == 0)) rfl
def empty : Both (M1.Total.yields Sparse.none.den) :=
  Via.done (Sparse.none,UK3.zero) rfl

#guard modes.all fun b => Id.run do
  let some (_,r) := (inputs b one empty).run | return false
  return supp r 0 == b.live && !supp r 1

-- One and the same slot can be charged in the source even though
-- the already placed body has no result dependency.
#guard Id.run do
  let some (_,r) := (placedRedex reuse one empty).run | return false
  return !(supp r 0)

-- A second substitution would incorrectly remove an outer variable.
#guard Id.run do
  let some (_,r) := (placedRedex reuse empty one).run | return false
  return supp r 0 && !(supp (Usage.replaceTop UK3.zero r) 0)

-- A failure on either side propagates through the ordinary Via.seq.
def fail : Both (fun _ => False) := Via.impossible (by simp)
#guard (inputs linear fail one).run.isNone && (inputs linear one fail).run.isNone
end DualUse.Tests
