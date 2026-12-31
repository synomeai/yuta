import DerivationIR
import WeaveTests

namespace DerivationIR.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests Weave

#guard (compile d U U).isNone
#guard (compile d (.lam .once linear A U) (.pi .once linear A A)).isNone

-- All six modes, including an erased index on which the second type depends.
def fields (x a : Expr) (live : Bool) : Bool := Id.run do
  let some r := compile d x a | return false
  let [l,h] := r.plan 1 | return false
  let .ok nf := r.compute 128 | return false
  return nf == r.normalize && (r.run 128).isSome && l.entry.isEmpty == !live &&
    h.entry == [.unit] && (r.plan 0).length == 1
#guard modes.all fun m => fields (pairV m) (pairTy m) m.live
#guard fields (.pack dep A U) dep false

-- Four independent allocations with the same local offset. Every permutation
-- must read back the original field order through the flat address view.
def four (k : Surface.Kernel) : Bool := Id.run do
  let a := Expr.sigma linear linear pair pair
  let z := Expr.intro "Bit" 0 []
  let y := Expr.intro "Bit" 1 []
  let some r := compile k (.pack a (.pack pair z y) (.pack pair y z)) a | return false
  let ps := r.plan 2
  if [0,1,2,8].map (fun n => (r.plan n).length) != [1,2,4,4] then return false
  let ids := List.finRange 4
  let p := fun i : Fin 4 => code ps i.val
  return ids.all fun a => ids.all fun b => ids.all fun c => ids.all fun e => Id.run do
    let w := [a,b,c,e]
    if w.eraseDups.length != 4 then return true
    let pool := drive (Arena.Live.retire k.fams.sig) p w
    return ids.all fun i => Id.run do
      let some ⟨_,[⟨_,.ptr 0⟩],[]⟩ := pool i | return false
      let some (.node _ tag,[]) := read pool (address i 0) | return false
      return tag == ([0,1,1,0][i.val]?).getD 2
#guard bitD.any four

-- Recursion and case analysis stay sequential inside each lane.
def shuffled (n : Nat) : Bool := Id.run do
  let some k := mixedK | return false
  let some r := compile k (.pack mixTy (foldN n) flipBit) mixTy | return false
  let ps := r.plan 10
  if ps.length != 2 then return false
  let cut := Arena.Live.retire k.fams.sig
  let p := fun i : Fin 2 => code ps i.val
  let some l := Weave.Tests.length? cut (p 0) (init (p 0)) 8192 | return false
  let some h := Weave.Tests.length? cut (p 1) (init (p 1)) 8192 | return false
  let xs := List.replicate l (0 : Fin 2)
  let ys := List.replicate h (1 : Fin 2)
  let w := (List.range (max l h)).flatMap fun i =>
    (if i < l then [0] else []) ++ (if i < h then [1] else [])
  return [xs ++ ys,ys ++ xs,w,w.reverse].all fun ids => Id.run do
    let pool := drive cut p ids
    return (List.finRange 2).all fun i => Id.run do
      let some ⟨_,[⟨_,.ptr t⟩],[]⟩ := pool i | return false
      let some (.node _ tag,[]) := read pool (address i t) | return false
      return tag == i.val
#guard [0,1,5,16].all shuffled

-- Shared reads beneath a binder stay in their original lane.
#guard Id.run do
  let some k := bitD | return false
  let some r := compile k aliasTerm pair | return false
  let [p] := r.plan 8 | return false
  let some (s,.ptr t) := CommonStep.Machine.run (Arena.Live.retire k.fams.sig) p 128 | return false
  let some (.pair,fs) := Arena.Pop.get s.rows t | return false
  return Model.vals fs == [.ptr 0,.ptr 2]
-- Use only the public entry point. One step per live field, no step for
-- the erased field. An extra step on a completed lane is rejected.
#guard Id.run do
  let some r := compile d (.pack dep A U) dep | return false
  let ps := r.plan 1
  if h : ps.length = 2 then
    let i : Fin ps.length := ⟨1,by omega⟩
    let e : Fin ps.length := ⟨0,by omega⟩
    let pool := launch d.fams.sig ps [i]
    let some ⟨_,[],[]⟩ := pool e | return false
    let some ⟨_,[⟨_,.unit⟩],[]⟩ := pool i | return false
    return (launch d.fams.sig ps [i,i] i).isNone &&
      (launch d.fams.sig ps [e] e).isNone
  else return false


-- One source visit produces both targets and the expanded expression.
def together (k : Surface.Kernel) (x a : Expr) : Bool := Id.run do
  let alg := Fused.Algebra.structured.product Fused.Algebra.machine
  let some o := Fused.compileFor alg k x a | return false
  let tree : Tree := o.payload.1
  let p : Program := o.payload.2
  let .ok nf := o.compute 4096 | return false
  return tree.lower.program.entry == p.entry && tree.lower.program.blocks == p.blocks &&
    nf == o.normalize () && (Arena.RegionRun.evaluate p 8192).isSome

#guard modes.all fun m => together d (pairV m) (pairTy m)
#guard together d (.pack dep A U) dep
#guard together d Fused.Tests.nested (.pi .once linear A (.pi .once .index A A))
#guard together d (.app (.app Fused.Tests.nested U) U) A
#guard bitD.any fun k => together k aliasTerm pair && together k flipBit bit
#guard natD.any fun k => [0,1,5,16].all fun n => together k (foldN n) nty
#guard (Fused.compileFor (Fused.Algebra.structured.product Fused.Algebra.machine) d U U).isNone

-- Structured module cache and a captured variable under an erased binder.
#guard Id.run do
  let some k := d.push (.const "v" ⟨reuse,A⟩ (some U)) | return false
  if h : k.module.items.all (·.body.isSome) then
    let cache := Fused.prepareFor Fused.Algebra.structured k (List.all_eq_true.mp h)
    let some o := Fused.emitWith k cache (.global "v") A | return false
    let .imm := (o.payload : Tree) | return false
    let some r := compile k Fused.Tests.nested (.pi .once linear A (.pi .once .index A A))
      | return false
    let .fn _ _ _ _ (.fn _ _ _ source (.var 1)) := r.tree | return false
    return source == .var 1 && o.normalize () == U
  else return false
end DerivationIR.Tests
