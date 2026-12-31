import ViaReturn
import BindingFlowTests

namespace ViaReturn.Tests
open UK2 OneContext Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests

def compare (k : Surface.Kernel) (x a : Expr) : Bool := Id.run do
  let some q := ViaReturn.compile k x a | return false
  let some ref := BindingFlow.compile k x a | return false
  return WalkEmit.Tests.same q.schedule.program ref.schedule.program &&
    [false,true].all fun full => (List.range 5).all fun i =>
      q.support full i == ref.support full i && q.schedule.uses i == ref.schedule.uses i

#guard modes.all fun b => modes.all fun c =>
  let ty := Expr.sigma b c A A
  let ann := Expr.app (.lam .once .index A ty) U
  compare d (.pack ty U U) ty && compare d (.pack ann U U) ty
#guard compare d (.pack dep A U) dep
#guard compare d (.split (pairV .index) A (.var 0)) A
#guard compare d capture (.pi .once linear A (.pi .once .index A A))
#guard compare d (.app (.app capture U) U) A
#guard [linear,YutaUsage.Grant.index].all fun m =>
  let f := Expr.pi .once m A A
  compare d (.lam .once linear f (.app (.var 0) U)) (.pi .once linear f A)
#guard bitD.any fun k => compare k aliasTerm Arena.Tests.pair && compare k flipBit bit
#guard natD.any fun k => [0,1,5,16].all fun n => compare k (foldN n) nty
#guard mixedK.any fun k => compare k (.pack mixTy (foldN 5) flipBit) mixTy
#guard Id.run do
  let some k := d.push (.const "x" ⟨reuse,A⟩ (some U)) | return false
  return compare k (.global "x") A

#guard (ViaReturn.compile d U U).isNone
#guard (ViaReturn.compile d (.intro "missing" 0 []) A).isNone
#guard bitD.any fun k => (ViaReturn.compile k (.intro "Bit" 2 []) bit).isNone
#guard (ViaReturn.compile d (.lam .once linear A (.pack (pairTy linear) (.var 0) (.var 0)))
  (.pi .once linear A (pairTy linear))).isNone
#guard Id.run do
  let n : Known d.fams (scope d.module.items) := d.module.eq ▸ d.module.known
  let .yes v := WalkWith.walkBoth d.log.tabled.table.2.ready n (d.entry (.lam .once linear A U))
    | return false
  let env := (BindingFlow.cache d (by intro i h; cases h)).env
  return ((ViaReturn.result v BindingFlow.target env).use false).run.isSome && ((ViaReturn.result v BindingFlow.target env).use true).run.isNone

-- The total bill is identical. Only the directly returned variable retains its shell.
def openAt (d : Surface.Kernel) (t ty : Expr) : Option BindingFlow.Produced := do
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
        ViaReturn.checkAt tab ⟨ctx.known.bind ok b ⟨l,j⟩,ctx.env.bind BindingFlow.target b⟩
          (d.writeAt 1 t) (d.writeAt 1 ty)
      | _,_ => none
  else none

#guard bitD.any fun k => Id.run do
  let some x := openAt k (.var 0) bit | return false
  let some y := openAt k (invert (.var 0)) bit | return false
  return x.schedule.uses 0 && y.schedule.uses 0 && x.ask true 0 && !x.ask false 0 && !y.ask true 0

#print axioms ViaReturn.projection
#print axioms ViaReturn.returning
#print axioms ViaReturn.open_eq
#guard bitD.any fun k => Id.run do
  if h : k.module.items.all (·.body.isSome) then
    let cache := WalkEmit.cache k (List.all_eq_true.mp h)
    let a := Expr.sigma linear linear Arena.Tests.pair Arena.Tests.pair
    let l := Expr.intro "Bit" 0 []
    let r := Expr.intro "Bit" 1 []
    let t := Expr.pack a (.pack Arena.Tests.pair l r) (.pack Arena.Tests.pair r l)
    let some o := ViaReturn.entry cache t a | return false
    let piece : ResourceAlgebra.Piece := o.term.gen id
    return [0,1,2,8].map (fun depth => (piece.lanes depth).length) == [1,2,4,4]
  else return false

#print axioms ViaReturn.entry_eq
#print axioms ViaReturn.buy_eq
#print axioms ViaReturn.check_eq
#print axioms ViaReturn.parallel
#print axioms ViaReturn.order
#print axioms ViaReturn.allRules
end ViaReturn.Tests
