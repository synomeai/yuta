import Composition
import WeaveTests

namespace Composition.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests Weave

def same (l h : Program) := l.entry == h.entry && l.blocks == h.blocks

def check (k : Surface.Kernel) (x a : Expr) : Bool := Id.run do
  let some o := joint k x a | return false
  let some ref := ResourceAlgebra.compile k x a | return false
  let .ok nf := o.compute 8192 | return false
  let p : Plan := o.payload
  let [s] := emit 0 p | return false
  return nf == o.normalize () && same s ref.frag.program &&
    (CommonStep.Machine.run (Arena.Live.retire k.fams.sig) s 8192).isSome &&
    [0,1,2,8].all fun n =>
      let xs := emit n p
      let ys := ref.lanes n
      xs.length == ys.length && (xs.zip ys).all fun (l,h) => same l h

#guard (compile d U U).isNone
#guard (compile d (.lam .once linear A U) (.pi .once linear A A)).isNone
#guard modes.all fun m => check d (pairV m) (pairTy m)
#guard check d (.pack dep A U) dep
#guard check d Fused.Tests.nested (.pi .once linear A (.pi .once .index A A))
#guard bitD.any fun k => check k aliasTerm pair && check k flipBit bit
#guard natD.any fun k => [0,1,5,16].all fun n => check k (foldN n) nty
#guard mixedK.any fun k => check k (.pack mixTy (foldN 5) flipBit) mixTy

-- Recover every cut from the same value, in either order. Check the
-- physical addresses for all 24 serializations of a single parallel round.
#guard bitD.any fun k => Id.run do
  let a := Expr.sigma linear linear pair pair
  let z := Expr.intro "Bit" 0 []
  let y := Expr.intro "Bit" 1 []
  let some p := compile k (.pack a (.pack pair z y) (.pack pair y z)) a | return false
  if [2,0,8,1].map (fun n => (emit n p).length) != [4,1,4,2] then return false
  if (emit 2 p).length = 4 then
    let ids := List.finRange (emit 2 p).length
    let jobs := fun i : Fin (emit 2 p).length => DerivationIR.code (emit 2 p) i.val
    let pool := ResourceAlgebra.batch (Arena.Live.retire k.fams.sig) jobs
      (fun i => some (init (jobs i))) ids
    return ids.all fun i => ids.all fun j => ids.all fun l => ids.all fun m => Id.run do
      let order := [i,j,l,m]
      if order.eraseDups.length != 4 then return true
      let mem := memory k.fams.sig 2 p order
      return ids.all fun t => Id.run do
        let addr := DerivationIR.address t 0
        let some (.node _ tag,[]) := mem addr | return false
        let some (.node _ other,[]) := DerivationIR.read pool addr | return false
        return tag == other && tag == ([0,1,1,0][t.val]?).getD 2
  else return false

-- The erased position stays empty even when the live field allocates.
#guard bitD.any fun k => Id.run do
  let a := Expr.sigma .index linear A bit
  let some p := compile k (.pack a U (.intro "Bit" 1 [])) a | return false
  if h : (emit 1 p).length = 2 then
    let mem := memory k.fams.sig 1 p [⟨1,by omega⟩]
    let some (.node _ tag,[]) := mem 1 | return false
    return tag == 1 && (mem 0).isNone
  else return false

end Composition.Tests
