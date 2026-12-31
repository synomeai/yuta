import WalkEmit
import WeaveTests

namespace WalkEmit.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests Weave

def same (l r : Program) := l.entry == r.entry && l.blocks == r.blocks

-- One visit, two consumers. Asking for erased demand between the consumer
-- requests must leave the live bill and all lane choices unchanged.
open OneContext in
#guard modes.all fun m => Id.run do
  let t := d.entry (pairV m)
  let n : Known d.fams (scope d.module.items) := d.module.eq ▸ d.module.known
  let .yes v := WalkWith.walkBoth d.log.tabled.table.2.ready n t | return false
  let live := (v.resume (.use true)).run
  let some (_,a) := (Fused.realize (src := target) v (cache d (by intro i h; cases h)).env).run | return false
  let some _ := (v.resume (.use false)).run | return false
  let machine := Fused.runtime Fused.Algebra.machine
  let env := (Fused.prepareSource machine d (by intro i h; cases h)).env
  let some (_,b) := (Fused.realize (src := machine) v env).run | return false
  let piece : ResourceAlgebra.Piece := a.gen id
  let frag : Frag := b.gen id
  return live.isSome && (v.good.use true).run.isSome && same piece.frag.program frag.program &&
    (piece.lanes 0).length == 1 && (piece.lanes 1).length == 2

-- The term is well typed. Only a live use must consume the linear binder.
open OneContext in
#guard Id.run do
  let n : Known d.fams (scope d.module.items) := d.module.eq ▸ d.module.known
  let .yes v := WalkWith.walkBoth d.log.tabled.table.2.ready n (d.entry (.lam .once linear A U))
    | return false
  return (v.resume (.use false)).run.isSome && (v.resume (.use true)).run.isNone &&
    (Fused.realize (src := target) v (cache d (by intro i h; cases h)).env).run.isNone

-- Only the test invokes the old compiler.
def compare (k : Surface.Kernel) (x a : Expr) : Bool := Id.run do
  let some input := compile k x a | return false
  let some ref := RulesOnly.check k x a | return false
  let .ok nf := compute input 8192 | return false
  let .ok old := RulesOnly.compute ref 8192 | return false
  let [p] := programs input 0 | return false
  return nf == old && nf == normal input && same p (program input) &&
    (run input 8192).isSome && [0,1,2,8].all fun n =>
      let xs := programs input n
      let ys := RulesOnly.programs ref n
      xs.length == ys.length && (xs.zip ys).all fun (l,h) => same l h

-- Identical demand and inferred type do not determine the constructor.
#guard bitD.any fun k => Id.run do
  let some l := compile k (.intro "Bit" 0 []) bit | return false
  let some r := compile k (.intro "Bit" 1 []) bit | return false
  let .none := l.val.usage | return false
  let .none := r.val.usage | return false
  return l.val.inferred == r.val.inferred && !(same (program l) (program r))

#guard (compile d U U).isNone
#guard (compile d (.lam .once linear A U) (.pi .once linear A A)).isNone
-- Both fields may disappear independently. The annotation must first
-- reduce to a sigma, so reading its surface constructor would lose modes.
#guard modes.all fun b => modes.all fun c =>
  let ty := Expr.sigma b c A A
  let ann := Expr.app (.lam .once .index A ty) U
  compare d (.pack ty U U) ty && compare d (.pack ann U U) ty
#guard (compile d (.intro "missing" 0 []) A).isNone
#guard bitD.any fun k => (compile k (.intro "Bit" 2 []) bit).isNone
#guard compare d (.pack dep A U) dep
#guard [linear,YutaUsage.Grant.index].all fun m =>
  let f := Expr.pi .once m A A
  compare d (.lam .once linear f (.app (.var 0) U)) (.pi .once linear f A)
#guard (compile d (.lam .once linear A (.pack (pairTy linear) (.var 0) (.var 0)))
  (.pi .once linear A (pairTy linear))).isNone
#guard compare d capture (.pi .once linear A (.pi .once .index A A))
#guard compare d (.app (.app capture U) U) A
#guard bitD.any fun k => compare k aliasTerm Arena.Tests.pair && compare k flipBit bit
#guard natD.any fun k => [0,1,5,16].all fun n => compare k (foldN n) nty
#guard mixedK.any fun k => compare k (.pack mixTy (foldN 5) flipBit) mixTy
#guard Id.run do
  let some k := d.push (.const "x" ⟨reuse,A⟩ (some U)) | return false
  return compare k (.global "x") A

-- A fresh outer pair, four independent allocations, all 24 schedules.
#guard bitD.any fun k => Id.run do
  let a := Expr.sigma linear linear Arena.Tests.pair Arena.Tests.pair
  let l := Expr.intro "Bit" 0 []
  let r := Expr.intro "Bit" 1 []
  let t := Expr.pack a (.pack Arena.Tests.pair l r) (.pack Arena.Tests.pair r l)
  let some input := compile k t a | return false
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
  let some l := compile d (Projection.Limits.piTy .once) A | return false
  let some r := compile d (Projection.Limits.piTy .many) A | return false
  return same (program l) (program r) && normal l != normal r


-- One module preparation, two different entries, and two references to
-- one definition. Sharing the definition must not collapse field positions.
#guard Id.run do
  let some k := d.push (.const "q" ⟨reuse,A⟩ (some U)) | return false
  if h : k.module.items.all (·.body.isSome) then
    let c := cache k (List.all_eq_true.mp h)
    let some l := compileWith c (.global "q") A | return false
    let s := pairTy linear
    let some r := compileWith c (.pack s (.global "q") (.global "q")) s | return false
    let [a,b] := programs r 1 | return false
    return same a (program l) && same b a && (run r 64).isSome &&
      (compileWith c (.global "q") U).isNone
  else return false

-- Reuse a compiled result for multiple schedules of unequal length.
#guard mixedK.any fun k => Id.run do
  let some o := compile k (.pack mixTy (foldN 16) flipBit) mixTy | return false
  let [l,r] := programs o 8 | return false
  let cut := Arena.Live.retire k.fams.sig
  let some a := Weave.Tests.length? cut l (init l) 8192 | return false
  let some b := Weave.Tests.length? cut r (init r) 8192 | return false
  let xs := List.replicate a false
  let ys := List.replicate b true
  let alt := (List.range (max a b)).flatMap fun i =>
    (if i < a then [false] else []) ++ (if i < b then [true] else [])
  return [alt,alt.reverse,xs ++ ys,ys ++ xs].all fun ids =>
    let pool := drive cut (fun i : Bool => if i then r else l) ids
    [false,true].all fun i => Id.run do
      let some s := pool i | return false
      return s.code.isEmpty && Weave.Tests.tag s == some i.toNat

end WalkEmit.Tests
