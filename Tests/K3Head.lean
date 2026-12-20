import Tests.K2Convert

namespace Yuta.K2.Tests.Head
open Conv Resources

-- Erased type application in function position followed by a live step.
def pass : Term 0 := .app (.lam .once .linear onceTy (.var 0)) idOnce
def hidden : Term 0 := .lam .once .ghostReuse (.univ 1) (wk pass)
def mixed : Term 0 := .app (.app (.lam .once .ghostReuse (.univ 1)
  (wk (.lam .once .linear onceTy (.var 0)))) (.univ 0)) idOnce

example : Heads mixed 1 idOnce :=
  .more (.fn .beta) (.more .beta .refl)
#guard (Conv.compile 8 .nil mixed).bind (Code.run 1) == some rid
#guard (Conv.compile 8 .nil mixed).bind (Code.run 0) == none

-- Weak head stops at every source lambda. A ghost lambda disappears.
theorem reverseFails :
    (∀ b u, ¬ Conv.Head hidden b u) ∧
    Conv.compile 8 .nil hidden = some (.app rid rid) ∧
    (rid.app rid).step = some rid := by
  refine ⟨?_,rfl,rfl⟩
  intro b u h
  cases h

end Yuta.K2.Tests.Head
