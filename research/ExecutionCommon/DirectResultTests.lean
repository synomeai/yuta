import DirectResult
import BindingFlowTests

namespace DirectResult.Tests
open UK2 OneContext Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests

-- Exercise the new target in an open context, before any substitution
-- of the test variable. The checker returns the actual sparse bill.
def openAt (d : Surface.Kernel) (t ty : Expr) : Option (Sparse × Out Frag) := do
  if h : d.module.items.all (·.body.isSome) then
    let tab := d.log.tabled
    let ctx := Fused.prepare (src := target) tab d.module.items d.module.built
      (List.all_eq_true.mp h)
    let ok := tab.table.2.ready
    match (OneContext.walk ok ctx.known (d.entry bit)).sorted ok ctx.known.formed with
    | .no _ => none
    | .yes ty' _ l j =>
      let b := Binder.mk reuse ty'.out
      match asksR ok ctx.known.formed b ⟨l,j⟩, Via.existsR (ty'.use false) with
      | .isTrue _,.isTrue _ =>
        match ViaReturn.check target tab (ctx.known.bind ok b ⟨l,j⟩)
            (ctx.env.bind target b) (d.writeAt 1 t) (d.writeAt 1 ty) with
        | .no _ => none
        | .yes o => some (o.usage,o.term.gen id)
      | _,_ => none
  else none

-- Same Bit, same live use, same full dependence, same freshness.
-- Only the direct variable allows its shell to be forgotten when opened.
#guard bitD.any fun k => Id.run do
  let some (u,x) := openAt k (.var 0) bit | return false
  let unpack := Expr.split (.pack (.sigma linear .index bit A) (.var 0) U) bit (.var 1)
  let some (v,y) := openAt k unpack bit | return false
  return (u.den 0).get 1 == (v.den 0).get 1 &&
    x.1.uses 0 && y.1.uses 0 && full Frag.uses x 0 && full Frag.uses y 0 &&
    !fresh x && !fresh y && !fields x 0 && fields y 0

#guard bitD.any fun k => Id.run do
  let some (_,y) := openAt k (.app (.lam .once linear bit (.var 0)) (.var 0)) bit | return false
  return y.2.isNone && full Frag.uses y 0 && !fields y 0

#guard bitD.any fun k => Id.run do
  let some (_,x) := openAt k (invert (.var 0)) bit | return false
  return x.1.uses 0 && !(full Frag.uses x 0) && !fields x 0

def compare (k : Surface.Kernel) (x a : Expr) : Bool := Id.run do
  let some o := DirectResult.compile k x a | return false
  let some ref := BindingFlow.compile k x a | return false
  let q : Out Frag := o.payload
  return WalkEmit.Tests.same q.1.program ref.schedule.program && fresh q == ref.fresh &&
    (List.range 5).all fun i =>
      full Frag.uses q i == ref.ask true i && fields q i == ref.ask false i

#guard modes.all fun b => modes.all fun c =>
  let ty := Expr.sigma b c A A
  compare d (.pack ty U U) ty
#guard compare d (.pack dep A U) dep
#guard compare d (.app (.app capture U) U) A
#guard bitD.any fun k => compare k aliasTerm Arena.Tests.pair && compare k flipBit bit
#guard natD.any fun k => [0,1,5,16].all fun n => compare k (foldN n) nty
#guard (DirectResult.compile d U U).isNone
#guard (DirectResult.compile d (.lam .once linear A (.pack (pairTy linear) (.var 0) (.var 0)))
  (.pi .once linear A (pairTy linear))).isNone
end DirectResult.Tests
