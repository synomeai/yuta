import CommonIntro
import ConserveTests

namespace CommonStep.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Flow.Tests Arena.Conserve.Tests Arena.Tests

deriving instance BEq for Op

def normalizes (t expected : Expr) : Bool :=
  match Kernel.compute 1024 t with
  | .ok y => y == expected
  | _ => false

-- Open terms must stay neutral. Readback goes under binders.
#guard normalizes (.app (.var 0) U) (.app (.var 0) U)
#guard normalizes (.split (.var 0) A (.var 0)) (.split (.var 0) A (.var 0))
#guard normalizes (.lam .once linear A (.app (.lam .once linear A (.var 0)) (.var 0)))
  (.lam .once linear A (.var 0))
#guard match Kernel.compute 0 U with | .error _ => true | _ => false
#guard (Machine.execute d U A 0).isNone
#guard (Machine.execute d U U 20).isNone

#guard modes.all fun m =>
  normalizes (.split (pairV m) A (.var 0)) U &&
  (Machine.execute d (pairV m) (pairTy m) 64).isSome

#guard Id.run do
  let some k := bitD | return false
  let some (s,.ptr i) := Machine.execute k flipBit bit 128 | return false
  let some (.node key 1,[]) := Arena.Pop.get s.rows i | return false
  let result := Generate.Entry k (.intro "Bit" 1 [])
  return result == Expr.intro key 1 [] && normalizes (Generate.Entry k flipBit) result

#guard Id.run do
  let some k := bitD | return false
  let some (s,.ptr i) := Machine.execute k twins pair 128 | return false
  let some (.pair,fs) := Arena.Pop.get s.rows i | return false
  return Model.vals fs == [.ptr 0,.ptr 0]

#guard Id.run do
  let some k := bitD | return false
  let some (s,.ptr i) := Machine.execute k (.app Arena.Conserve.Tests.closure U) bit 128 | return false
  let some (.node key 0,[]) := Arena.Pop.get s.rows i | return false
  let result := Generate.Entry k (.intro "Bit" 0 [])
  return result == Expr.intro key 0 [] && normalizes (Generate.Entry k (.app Arena.Conserve.Tests.closure U)) result

#guard [0,1,2,5,16,32].all fun n => Id.run do
  let some k := natD | return false
  let some (s,.ptr i) := Machine.execute k (foldN n) nty 8192 | return false
  let some (.node key 0,[]) := Arena.Pop.get s.rows i | return false
  let result := Generate.Entry k z
  return result == Expr.intro key 0 [] && normalizes (Generate.Entry k (foldN n)) result

#guard Id.run do
  let some a := Fused.compile d (Projection.Limits.piTy .once) A | return false
  let some b := Fused.compile d (Projection.Limits.piTy .many) A | return false
  return a.program.entry == b.program.entry && a.program.blocks == b.program.blocks &&
    a.inferred == b.inferred && normalizes (Projection.Limits.piTy .once) (Projection.Limits.piTy .once)
    && normalizes (Projection.Limits.piTy .many) (Projection.Limits.piTy .many)

end CommonStep.Tests

namespace CommonStep.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Pop
open YutaUsage (Grant)

-- An untouched continuation distinguishes removing an erased field
-- from popping a value that belongs to the caller.
def sentinel : Slot := ⟨reuse,.ptr 87⟩
def roundTrip (i : Machine.Inputs) (op : Op) (bs : Blocks)
    (args rest expected : List Slot) : Bool := Id.run do
  let f : Arena.Frame Store :=
    ⟨⟨0,[]⟩,args ++ rest ++ [sentinel],[Machine.instruction i,op,.unit]⟩
  let some mid := Machine.step sparse bs f | return false
  let some last := Machine.step sparse bs mid | return false
  return last.stack == expected ++ [sentinel] && last.code == [.unit] && last.store.next == 1

def marked (m : Grant) (n : Nat) : List Slot :=
  if m.live then [⟨m,.ptr n⟩] else []

#guard modes.all fun l => modes.all fun r =>
  let fs := marked l 10 ++ marked r 11
  roundTrip (.pack () l r) (.split l r) [] (temps (Model.vals fs)) [] fs

#guard modes.all fun m =>
  let fs : List Slot := [⟨reuse,.ptr 10⟩,⟨linear,.ptr 11⟩]
  let arg := marked m 12
  roundTrip (.lam m 0 [reuse,linear]) .app [[]] (temps (Model.vals fs))
    (temps (Model.vals arg)) (arg ++ fs)

#guard modes.all fun m =>
  let fs := marked m 10 ++ marked reuse 11
  roundTrip (.intro "D" 1 [.index,m,reuse]) (.elim "D" [(42,0),(0,fs.length)]) [[]]
    (temps (Model.vals fs)) [] fs

#guard modes.all fun m =>
  let t := Expr.split (pairV m) (pairTy m) (.pack (pairTy m) (.var 1) (.var 0))
  normalizes t (pairV m) && (Machine.execute d t (pairTy m) 64).isSome

#guard Id.run do
  let some (s,.ptr i) := Machine.execute d (.pack dep A U) dep 64 | return false
  let some (.pair,fs) := Arena.Pop.get s.rows i | return false
  return fs == [⟨linear,.unit⟩] && normalizes (.pack dep A U) (.pack dep A U)

end CommonStep.Tests
