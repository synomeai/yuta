import SplitPays
import BindingFlowTests

namespace SplitPays.Tests
open UK2 UK3 OneContext Yuta.Memory Generate.Tests Arena.Tests DirectResult
open ResultSub (supp)

def same (a b : SplitUse.Pair) : Bool :=
  [0,1,2,3].all fun i => [0,1].all fun c =>
    (a.1 i).get c == (b.1 i).get c && (a.2 i).get c == (b.2 i).get c

-- A fresh x and f, then a definition y = f x. The new name y
-- denotes a use of f and x. Only x is retained by the application.
def placed (d : Surface.Kernel) : Bool := Id.run do
  if h : d.module.items.all (·.body.isSome) then
    let tab := d.log.tabled
    let ctx := Fused.prepare (src := target) tab d.module.items d.module.built
      (List.all_eq_true.mp h)
    let ok := tab.table.2.ready
    let .yes X _ l j := (OneContext.walk ok ctx.known (d.entry bit)).sorted ok ctx.known.formed
      | return false
    let xb := Binder.mk reuse X.out
    let .isTrue _ := asksR ok ctx.known.formed xb ⟨l,j⟩ | return false
    let n := ctx.known.bind ok xb ⟨l,j⟩
    let ty := Expr.pi .once Yuta.Memory.linear bit bit
    let .yes F _ k q := (OneContext.walk ok n (d.writeAt 1 ty)).sorted ok n.formed | return false
    let fb := Binder.mk Yuta.Memory.linear F.out
    let .isTrue _ := asksR ok n.formed fb ⟨k,q⟩ | return false
    let nn := n.bind ok fb ⟨k,q⟩
    let env := (ctx.env.bind target xb).bind target fb
    let t := Expr.app (.var 0) (.var 1)
    let .yes v := WalkWith.walkBoth ok nn t | return false
    let .yes old := ViaReturn.check target tab nn env t (d.writeAt 2 bit) | return false
    let n' := nn.put (m := Yuta.Memory.linear) (x := (((scope d.module.items).bind xb).bind fb).at_ t)
      (v.good.eq ▸ v.good.typed) (a := v.good.ty) v.good.formed
    let env' := env.put Yuta.Memory.linear (v.resume (.emit target env))
    let .yes body := WalkWith.walkBoth ok n' (.var 0) | return false
    let some a := ((SplitPays.derive body env').use true).run | return false
    let some ref := ((SplitUse.derive body env').use true).run | return false
    let r := SplitPays.bind (SplitPays.bind base)
    let pair := a (SplitPays.put r old.usage.den)
    let prev := ref (Usage.replaceTop old.usage.den ∘ extend (extend (extend id)))
    return same pair prev && !supp pair.1 0 && supp pair.1 1 &&
      supp pair.2 0 && !supp pair.2 1 && supp (den a) 0 && !supp (den a) 1
  else return false

#guard bitD.any placed

-- Alternate nested binders and definitions, checking both grade
-- channels against the original composite for every mode.
#guard modes.all fun b => Id.run do
  let w := plus (delta 0) (delta 1)
  let u := plus (times b.weight (delta 0)) (delta 2)
  let r := SplitPays.put (SplitPays.bind (SplitPays.put base w)) w
  let f := Usage.replaceTop w ∘ extend (extend (Usage.replaceTop w ∘ extend id))
  return [0,1,2].all fun i =>
    let m := fun j => j == i
    same (r m u) (SplitUse.cut m (f u))

#guard Id.run do
  let u := delta 0
  let a := base (fun _ => true) u
  let b := base (fun _ => false) u
  return !(same (add a b) (SplitUse.merge a b)) &&
    same (SplitUse.merge a b) (SplitUse.merge b a)

end SplitPays.Tests
