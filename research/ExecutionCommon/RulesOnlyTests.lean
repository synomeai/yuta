import RulesOnly
import WeaveTests

namespace RulesOnly.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests Weave

def same (l r : Program) := l.entry == r.entry && l.blocks == r.blocks

-- Only the test invokes the old compiler.
def compare (k : Surface.Kernel) (x a : Expr) : Bool := Id.run do
  let some input := RulesOnly.check k x a | return false
  let some ref := DerivationIR.compile k x a | return false
  let .ok nf := compute input 8192 | return false
  let .ok old := ref.compute 8192 | return false
  let [p] := programs input 0 | return false
  return nf == old && nf == normal input && same p (program input) &&
    (run input 8192).isSome && [0,1,2,8].all fun n =>
      let xs := programs input n
      let ys := ref.plan n
      xs.length == ys.length && (xs.zip ys).all fun (l,h) => same l h

#guard (RulesOnly.check d U U).isNone
#guard (RulesOnly.check d (.lam .once linear A U) (.pi .once linear A A)).isNone
#guard modes.all fun m => compare d (pairV m) (pairTy m)
#guard compare d (.pack dep A U) dep
#guard compare d capture (.pi .once linear A (.pi .once .index A A))
#guard compare d (.app (.app capture U) U) A
#guard bitD.any fun k => compare k aliasTerm pair && compare k flipBit bit
#guard natD.any fun k => [0,1,5,16].all fun n => compare k (foldN n) nty
#guard mixedK.any fun k => compare k (.pack mixTy (foldN 5) flipBit) mixTy
#guard Id.run do
  let some k := d.push (.const "x" ⟨reuse,A⟩ (some U)) | return false
  return compare k (.global "x") A

-- A fresh outer pair, four independent allocations, all 24 schedules.
#guard bitD.any fun k => Id.run do
  let a := Expr.sigma linear linear pair pair
  let l := Expr.intro "Bit" 0 []
  let r := Expr.intro "Bit" 1 []
  let t := Expr.pack a (.pack pair l r) (.pack pair r l)
  let some input := RulesOnly.check k t a | return false
  if [0,1,2,8].map (fun n => (programs input n).length) != [1,2,4,4] then return false
  let ps := programs input 2
  let ids := List.finRange ps.length
  return ids.all fun i => ids.all fun j => ids.all fun b => ids.all fun c => Id.run do
    let w := [i,j,b,c]
    if w.eraseDups.length != 4 then return true
    let pool := DerivationIR.launch k.fams.sig ps w
    return ids.all fun z => Id.run do
      let some ⟨_,[⟨_,.ptr 0⟩],[]⟩ := pool z | return false
      let some (.node _ tag,[]) := DerivationIR.read pool (DerivationIR.address z 0) | return false
      return tag == ([0,1,1,0][z.val]?).getD 2

-- Deliberately ask for both logical answers from identical serial code.
#guard Id.run do
  let some l := RulesOnly.check d (Projection.Limits.piTy .once) A | return false
  let some r := RulesOnly.check d (Projection.Limits.piTy .many) A | return false
  return same (program l) (program r) && normal l != normal r

end RulesOnly.Tests
