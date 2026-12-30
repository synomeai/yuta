import BindingFlow
import WalkEmitTests

namespace BindingFlow.Tests
open UK2 Yuta.Memory Generate.Tests

open WalkEmit.Tests (same)

def compare (t a : Expr) (fresh : Bool) := Id.run do
  let some ref := WalkEmit.compile d t a | return false
  let some direct := BindingFlow.compile d t a | return false
  let some cached := compileWith (cache d (by intro i h; cases h)) t a | return false
  let prog := WalkEmit.program ref
  return direct.fresh == fresh && cached.fresh == fresh &&
    same direct.code.frag.program prog && same cached.code.frag.program prog

#guard modes.all fun m => compare (pairV m) (pairTy m) true
#guard compare U A false
#guard compare (.lam .once linear A (.var 0)) (.pi .once linear A A) true
#guard compare (.split (pairV .index) A (.var 0)) A false
#guard (BindingFlow.compile d (.var 0) A).isNone
#guard (compileWith (cache d (by intro i h; cases h)) (.var 0) A).isNone
#print axioms agrees
#print axioms cached
#print axioms producedFresh
end BindingFlow.Tests
