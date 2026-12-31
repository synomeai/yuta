import KernelAlgebra
import FusedTests

namespace Fused.KernelAlgebraTests
open UK2 Yuta.Memory Generate.Tests

-- Independent projections and the paired route, including exhaustion.
def agrees (k : Surface.Kernel) (x a : Expr) : Bool := Id.run do
  let some l := compileKernel k x a | return false
  let some r := compileSource (runtime Algebra.machine) k x a | return false
  let some o := compile k x a | return false
  let p : Program := r.emit
  if p.entry != o.program.entry || p.blocks != o.program.blocks then return false
  if l.normalize != o.normalize () then return false
  return [0,1,2,4,8,64,4096].all fun n =>
    match l.compute n, o.compute n, computeAt n (Generate.Entry k x) with
    | .ok a,.ok b,.ok c => a == b && b == c
    | .error _,.error _,.error _ => true
    | _,_,_ => false

#guard modes.all fun m => agrees d (pairV m) (pairTy m)
#guard agrees d (.pack dep A U) dep
#guard agrees d (.split (pairV .index) A (.var 0)) A
#guard agrees d Fused.Tests.nested (.pi .once linear A (.pi .once .index A A))
#guard agrees d (.app (.app Fused.Tests.nested U) U) A
#guard bitD.any fun k => agrees k flipBit bit
#guard natD.any fun k => [0,1,5,16].all fun n => agrees k (foldN n) nty
#guard (compileKernel d U U).isNone
#guard (compileSource (runtime Algebra.machine) d U U).isNone
#guard (compileKernel d (.lam .once linear A U) (.pi .once linear A A)).isNone

-- The two normal forms differ in an erased field, at the same result type.
#guard Id.run do
  let some k := bitD | return false
  let ty := Expr.sigma .index linear bit A
  let x := fun i => Expr.pack ty (.intro "Bit" i []) U
  let some l := compile k (x 0) ty | return false
  let some r := compile k (x 1) ty | return false
  return l.program.entry == r.program.entry && l.program.blocks == r.program.blocks &&
    l.normalize () != r.normalize () && agrees k (x 0) ty && agrees k (x 1) ty

-- Kernel alone can reuse a module cache. It can also be paired with itself.
#guard Id.run do
  let some k := d.push (.const "v" ⟨reuse,A⟩ (some U)) | return false
  if h : k.module.items.all (·.body.isSome) then
    let cache := prepareSource kernel k (List.all_eq_true.mp h)
    let some v := sourceWith k cache (.global "v") A | return false
    let some u := sourceWith k cache U A | return false
    let some pair := compileSource (kernel.product kernel) k (.global "v") A | return false
    return v.normalize == U && u.normalize == U &&
      pair.out == v.out && M1.Total.nf pair.out pair.strongOut == v.normalize
  else return false

end Fused.KernelAlgebraTests
