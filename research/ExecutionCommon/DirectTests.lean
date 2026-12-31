import Direct
import GenerateTests
import Arena

namespace Direct.Tests
open UK2 Yuta.Memory Generate.Tests

-- Compare actual entry code and every block, then execute the direct output
-- on the arena machine. Equality instances are confined to this test module.
deriving instance BEq for Op

def agrees (k : Surface.Kernel) (x ty : Expr) : Bool := Id.run do
  let some p := Direct.compile k x ty | return false
  let some r := Generate.generate k x ty | return false
  let q := r.lower.program
  return p.entry == q.entry && p.blocks == q.blocks && (Arena.evaluate p 8192).isSome

#guard modes.all fun m => agrees d (pairV m) (pairTy m)
#guard agrees d (.pack dep A U) dep
#guard agrees d (.split (pairV .index) A (.var 0)) A
#guard agrees d capture (.pi .once linear A (.pi .once .index A A))
#guard [linear,.index].all fun m =>
  let f := Expr.pi .once m A A
  agrees d (.lam .once linear f (.app (.var 0) U)) (.pi .once linear f A)
#guard match bitD with
  | some k => agrees k flipBit bit
  | none => false
#guard match natD with
  | some k => [0,1,2,5,16,32].all fun n => agrees k (foldN n) nty
  | none => false
#guard match d.push (.const "value" ⟨linear,A⟩ (some U)) with
  | some k => agrees k (.global "value") A
  | none => false

#guard (Direct.compile d U U).isNone
#guard (Direct.compile d (.lam .once linear A U) (.pi .once linear A A)).isNone
#guard (Direct.compile d (.lam .once linear A (.pack (pairTy linear) (.var 0) (.var 0)))
  (.pi .once linear A (pairTy linear))).isNone
#guard match d.push (.const "hole" ⟨linear,A⟩ none) with
  | some k => (Direct.compile k U A).isNone
  | none => false

-- The same universal equality also transports the arena's proof.
theorem arena {k x ty p} (ok : Direct.compile k x ty = some p) :
    ∃ a v, Arena.Rights.SafeReturn a v ∧
      ∃ n, ∀ m ≥ n, Arena.evaluate p m = some (Arena.finish a v) := by
  rw [Direct.compile_eq, Option.map_eq_some_iff] at ok
  obtain ⟨r,hit,rfl⟩ := ok
  obtain ⟨a,v,_,_,run,ret,_⟩ := Arena.checked hit
  exact ⟨a,v,ret,run⟩

#print axioms arena
end Direct.Tests
