import ResourceAlgebra
import WeaveTests

namespace ResourceAlgebra.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests Weave

#guard (compile d U U).isNone
#guard (compile d (.lam .once linear A U) (.pi .once linear A A)).isNone

def compareTargets (k : Surface.Kernel) (x a : Expr) : Bool := Id.run do
  let some r := DerivationIR.compile k x a | return false
  let some o := joint k x a | return false
  let some p := compile k x a | return false
  let .ok nf := o.compute 8192 | return false
  let q : Piece := o.payload
  let same := fun (l h : Program) => l.entry == h.entry && l.blocks == h.blocks
  return nf == r.normalize && (q.run k.fams.sig 8192).isSome &&
    same p.frag.program q.frag.program &&
    [0,1,2,8].all fun n =>
      let ps := r.plan n
      [p,q].all fun z => (z.lanes n).length == ps.length &&
        ((z.lanes n).zip ps).all fun (l,h) => same l h

#guard modes.all fun m => compareTargets d (pairV m) (pairTy m)
#guard compareTargets d (.pack dep A U) dep
#guard compareTargets d Fused.Tests.nested (.pi .once linear A (.pi .once .index A A))
#guard bitD.any fun k => compareTargets k aliasTerm pair && compareTargets k flipBit bit
#guard natD.any fun k => [0,1,5,16].all fun n => compareTargets k (foldN n) nty
#guard mixedK.any fun k => compareTargets k (.pack mixTy (foldN 5) flipBit) mixTy

-- Each lane allocates offset zero in the same round. Read the four
-- distinct physical cells, including after a reversed serialization.
#guard bitD.any fun k => Id.run do
  let a := Expr.sigma linear linear pair pair
  let z := Expr.intro "Bit" 0 []
  let y := Expr.intro "Bit" 1 []
  let some r := compile k (.pack a (.pack pair z y) (.pack pair y z)) a | return false
  let ps := r.lanes 2
  if ps.length != 4 then return false
  let jobs := fun i : Fin 4 => DerivationIR.code ps i.val
  let ids := List.finRange 4
  let cut := Arena.Live.retire k.fams.sig
  let pool := batch cut jobs (fun i => some (init (jobs i))) ids
  return [pool,drive cut jobs ids.reverse].all fun s =>
    ids.all fun i => Id.run do
      let some ⟨_,[⟨_,.ptr 0⟩],[]⟩ := s i | return false
      let some (.node _ tag,[]) := DerivationIR.read s (DerivationIR.address i 0) | return false
      return tag == ([0,1,1,0][i.val]?).getD 2

-- An erased dependent index occupies a logical slot without a physical row.
#guard bitD.any fun k => Id.run do
  let a := Expr.sigma .index linear A bit
  let some p := compile k (.pack a U (.intro "Bit" 1 [])) a | return false
  if h : (p.lanes 1).length = 2 then
    let i : Fin (p.lanes 1).length := ⟨1,by omega⟩
    let mem := p.memory k.fams.sig 1 [i]
    let some (.node _ tag,[]) := mem 1 | return false
    return tag == 1 && (mem 0).isNone
  else return false
end ResourceAlgebra.Tests
