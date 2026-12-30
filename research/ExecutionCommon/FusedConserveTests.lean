import FusedConserve
import ConserveTests

namespace FusedConserveTests
open UK2 Yuta.Memory Generate.Tests Arena Arena.Flow.Tests Arena.Transfer.Tests
open Arena.Conserve.Tests Arena.Tests

-- Any extra target can accompany the machine, including one which erases
-- everything. Use the bill after renaming, under an arbitrary substitution.
open UK3 Fused in
example (B : Algebra) {s g h t u b σ r ρ} {f : Nat → List Nat}
    (c : Code (Algebra.machine.product B) s g t)
    (maps : Param.Maps s (sub ρ) g h) (closed : (Param.flat s).slots = [])
    (sp : Param.Spends (Param.flat s) h (UK3.run (sub ρ) t) u)
    (st : Stock s b h σ r u (c.gen ρ).1.uses)
    (empty : ∀ i, shareAt s b.ty i → f i = []) :
    burn (c.gen ρ).1.uses r = Conserve.residual u r ∧
    Conserve.rights f (selectEnv (c.gen ρ).1.uses r) = Conserve.due f u r :=
  let proof := c.conserve (fun z => z.1.uses)
    (Algebra.product_reads .machine B Frag.uses Algebra.machine_reads) maps closed sp st empty
  ⟨proof.1,proof.2.1⟩

def run (x ty : Expr) := bitD.bind fun k => Fused.execute k x ty 1024

#guard Id.run do
  let some (s,.ptr 2) := run twins pair | return false
  let [(2,.pair,fs),(0,.node _ 0,[])] := s.rows | return false
  return fs == [⟨linear,.ptr 0⟩,⟨linear,.ptr 0⟩]

#guard (run (.split (.pack (.sigma linear .index bit A) off U)
  pair (.pack pair (.var 1) (.var 1))) pair).isNone

#guard Id.run do
  let some (s,.ptr 2) := run closure (.pi .once .index A bit) | return false
  let [(2,.fn ..,fs),(0,.node _ 0,[])] := s.rows | return false
  return fs == [⟨reuse,.ptr 0⟩]

#guard Id.run do
  let some (s,.ptr 0) := run (.app closure U) bit | return false
  let [(0,.node _ 0,[])] := s.rows | return false
  return true

#guard (Fused.execute d U A 0).isNone
#guard modes.all fun m => (Fused.execute d (pairV m) (pairTy m) 64).isSome

-- Reuse one compiled module across different recursive entry terms.
#guard Id.run do
  let some k := mixedK | return false
  if h : k.module.items.all (·.body.isSome) then
    let cache := Fused.init k (List.all_eq_true.mp h)
    return [0,1,2,4,16].all fun n => Id.run do
      let result := Fused.compileWith k cache (mix n) mixTy
      let some (s,.ptr i) := Fused.evaluate k result 8192 | return false
      let some (.pair,fs) := Pop.get s.rows i | return false
      let [.ptr j,.ptr 0] := Model.vals fs | return false
      let some (.node _ 0,[]) := Pop.get s.rows 0 | return false
      let some (.node _ 0,[]) := Pop.get s.rows j | return false
      return j != 0 && s.rows.length == 2*n+3
  else return false
end FusedConserveTests
