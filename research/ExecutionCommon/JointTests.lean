import JointResult
import FusedTests
import ConserveTests

namespace Fused.JointTests
open UK2 Yuta.Memory Generate.Tests Arena.Flow.Tests Arena.Conserve.Tests Arena.Tests

-- One compile call for every projection. Varying fuel includes exhaustion.
def checkAll (k : Surface.Kernel) (t a : Expr) : Bool := Id.run do
  let some o := Fused.compile k t a | return false
  let source := Generate.Entry k t
  let .ok nf := UK2.computeAt 4096 source | return false
  let some _ := o.run k 8192 | return false
  if o.normalize () != nf then return false
  return [0,1,2,3,4,8,64,4096].all fun n =>
    match o.compute n,UK2.computeAt n source with
    | .ok x,.ok y => x == y && x == nf
    | .error _,.error _ => true
    | _,_ => false

#guard modes.all fun m => checkAll d (pairV m) (pairTy m)
#guard modes.all fun m =>
  checkAll d (.split (pairV m) (pairTy m) (.pack (pairTy m) (.var 1) (.var 0))) (pairTy m)
#guard checkAll d (.pack dep A U) dep
#guard checkAll d capture (.pi .once linear A (.pi .once .index A A))
#guard checkAll d (.app (.app Fused.Tests.nested U) U) A
#guard checkAll d (.lam .once linear (.pi .once linear A A) (.app (.var 0) U))
  (.pi .once linear (.pi .once linear A A) A)
#guard match bitD with
  | some k => checkAll k flipBit bit && checkAll k twins Arena.Tests.pair &&
      checkAll k (.app Arena.Conserve.Tests.closure U) bit
  | _ => false
#guard match natD with
  | some k => [0,1,2,5,16,32].all fun n => checkAll k (foldN n) nty
  | _ => false
#guard match mixedK with
  | some k => [0,1,5,16].all fun n => checkAll k (mix n) mixTy
  | _ => false

-- Both fields are live. The two evaluation orders differ even without
-- erasing either component. The result must preserve their logical order.
#guard Id.run do
  let some k := bitD | return false
  let t := Expr.pack Arena.Tests.pair (.intro "Bit" 0 []) (.intro "Bit" 1 [])
  let some o := Fused.compile k t Arena.Tests.pair | return false
  let .pack ty l r := Generate.Entry k t | return false
  let .ask (.eval [] a) cont := o.order () | return false
  let .ask (.eval [] x) next := cont (.univ 0) | return false
  let .ask (.eval [] y) _ := next (.univ 0) | return false
  let [.intro _ 1 [],.intro _ 0 [],.pack ..] := o.program.entry | return false
  let some (s,.ptr i) := o.run k 32 | return false
  let some (.pair,fs) := Arena.Pop.get s.rows i | return false
  return a == ty && x == l && y == r && o.normalize () == Expr.pack ty l r &&
    Model.vals fs == [.ptr 1,.ptr 0]

#guard Id.run do
  let some k := d.push (.const "v" ⟨linear,A⟩ (some U)) | return false
  if h : k.module.items.all (·.body.isSome) then
    let cache := Fused.init k (List.all_eq_true.mp h)
    let some o := Fused.compileWith k cache (.global "v") A | return false
    return o.normalize () == U && o.program.entry == [.unit]
  else return false

#guard (Fused.compile d (.lam .once linear A U) (.pi .once linear A A)).isNone
#guard (Fused.compile d U U).isNone
end Fused.JointTests
