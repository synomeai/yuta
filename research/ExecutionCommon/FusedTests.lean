import Fused
import DirectTests

namespace Fused.Tests
open UK2 Yuta.Memory Generate.Tests

def agrees (k : Surface.Kernel) (x ty : Expr) : Bool := Id.run do
  let some o := Fused.compile k x ty | return false
  let some p := Direct.compile k x ty | return false
  return o.program.entry == p.entry && o.program.blocks == p.blocks &&
    (Arena.evaluate o.program 8192).isSome

#guard modes.all fun m => agrees d (pairV m) (pairTy m)
#guard agrees d (.pack dep A U) dep
#guard agrees d (.split (pairV .index) A (.var 0)) A
#guard agrees d capture (.pi .once linear A (.pi .once .index A A))
#guard [linear,.index].all fun m =>
  let f := Expr.pi .once m A A
  agrees d (.lam .once linear f (.app (.var 0) U)) (.pi .once linear f A)

-- Substitution in a lambda application moves an open argument underneath
-- another binder. A stale load index would capture the erased binder.
def nested := Expr.lam .once linear A
  (.app (.lam .once linear A (.lam .once .index A (.var 1))) (.var 0))
#guard agrees d nested (.pi .once linear A (.pi .once .index A A))
#guard agrees d (.app (.app nested U) U) A

#guard match bitD with
  | some k => agrees k flipBit bit
  | none => false
#guard match natD with
  | some k => [0,1,2,5,16,32].all fun n => agrees k (foldN n) nty
  | none => false

-- The inferred type may differ syntactically from the expected type.
def aliasA := Expr.app (.lam .once linear (.univ 2) (.var 0)) A
#guard match Fused.compile d U aliasA with
  | some o => o.inferred == A && o.inferred != aliasA
  | none => false

-- The usage bill refers to the original module name even though the
-- definition's body has been inlined in the emitted program.
#guard match d.push (.const "v" ⟨linear,A⟩ (some U)) with
  | some k =>
    let x := Expr.global "v"
    match Fused.compile k x A with
    | some o => o.inferred == A &&
        [0,1].all (fun i => decide ((o.usage.den 0).get i = 1) && decide ((o.usage.den 1).get i = 0)) &&
        o.program.entry == [.unit] && agrees k x A
    | none => false
  | none => false

-- Two dependent definitions and two entry points sharing the same cache.
def cached : Bool := Id.run do
  let some k ← pure (d.push (.const "u" ⟨reuse,A⟩ (some U))) | return false
  let some k ← pure (k.push (.const "v" ⟨linear,A⟩ (some (.global "u")))) | return false
  if h : k.module.items.all (·.body.isSome) then
    let cache := Fused.init k (List.all_eq_true.mp h)
    let x := Expr.global "v"
    let y := Expr.app (.lam .once linear A (.var 0)) x
    let some u := Fused.compileWith k cache x A | return false
    let some v := Fused.compileWith k cache y A | return false
    return u.program.entry == [.unit] && v.program.entry == [.unit] &&
      u.program.blocks == v.program.blocks && agrees k y A
  else return false
#guard cached

#guard (Fused.compile d U U).isNone
#guard (Fused.compile d (.lam .once linear A U) (.pi .once linear A A)).isNone
#guard (Fused.compile d (.lam .once linear A (.pack (pairTy linear) (.var 0) (.var 0)))
  (.pi .once linear A (pairTy linear))).isNone
#guard match d.push (.const "hole" ⟨linear,A⟩ none) with
  | some k => (Fused.compile k U A).isNone
  | none => false

theorem arena {k x ty o} (ok : Fused.compile k x ty = some o) :
    ∃ a v, Arena.Rights.SafeReturn a v ∧
      ∃ n, ∀ m ≥ n, Arena.evaluate o.program m = some (Arena.finish a v) :=
  Direct.Tests.arena (by rw [← Fused.compile_eq,ok]; rfl)
#print axioms arena
end Fused.Tests
