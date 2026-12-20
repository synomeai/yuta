import research.K74

namespace Research.K74.Tests
open Research.K74.Pure Yuta.K7
#guard (check 20 .nil wrong).isSome
#guard (check 20 .nil (certify direct)).isSome
#guard (check 20 .nil (certify viaId)).isSome
#guard (check 20 .nil (certify wrong)).isNone
#guard (check 20 lawCtx transport).isSome
example : (check 20 lawCtx transport).map Prod.fst = some target := rfl
example : compile 20 (.bind .nil .linear verified) useImpl =
    some (.split (.var 0) (.var 0)) := rfl
theorem exchanged (x y : Nat) : eval direct x y = some (.atom x) ∧
    eval viaId x y = some (.atom x) := ⟨rfl,rfl⟩
end Research.K74.Tests

namespace Research.K74.Tests
open Research.K74.Pure Yuta.K7

-- Erased assumptions may be used to certify a bundled theorem, not as live code.
def ghosts := Ctx.bind (.bind (.bind (.bind .nil .reuse program) .reuse program)
  .ghostReuse (correct (.var 1))) .ghostReuse (correct (.var 1))
def sealed : Term 4 := .pack (.sigma .reuse .ghostReuse program (wk target)) (.var 2) transport
#guard (check 20 ghosts transport).isNone
example : compile 20 ghosts sealed = some (.pack (some (.var 0)) none) := rfl

end Research.K74.Tests
