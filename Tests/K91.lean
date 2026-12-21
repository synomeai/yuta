import research.K91

namespace Research.K91.Tests
open Yuta.K7 Yuta.Mixed K70.Borrow

def sample : VecT Nat 2 := cons 12 (cons 7 (nil Nat))
example : eraseVec Nat sample = [12,7] := rfl
example : thread Nat Nat sample 42 = ([12,7],42) := rfl

-- A locally legal one-shot body can be unsafe under repeated invocation.
example : (check 20 (branch .linear) (includeOuter .linear)).isSome = true := by decide +kernel
example : (check 20 (branch .erased) (includeOuter .erased)).isSome = true := by decide +kernel
example : stepOK .linear (includeOuter .linear) = false := by decide +kernel
example : stepOK .erased (includeOuter .erased) = false := by decide +kernel
example : stepOK .reuse (includeOuter .reuse) = true := by decide +kernel
example : stepOK .ghostReuse (includeOuter .ghostReuse) = true := by decide +kernel
example : stepOK .ghostReuse (includeOuter .linear) = false := by decide +kernel
example : stepOK .linear (.var 0) = true := by decide +kernel
example : stepOK .reuse (.var 1) = false := by decide +kernel
example : stepOK .reuse (.pack (pair key key) (.var 0) (.var 0)) = false := by decide +kernel

-- If the type checker treats child and result as two independent
-- owners, using both exactly once passes the old local test.
example : (check 20 (branch .linear)
    (.pack (pair key key) (.var 1) (.var 0))).isSome = true := by decide +kernel

-- A reusable field cannot hide a linear capture in the same branch.
example : stepOK .linear (includeOuter .reuse) = false := by decide +kernel

-- Equal use on exclusive paths, sequential addition would reject.
example : within .linear 1 = true ∧ within .linear (1 + 1) = false := by decide +kernel
end Research.K91.Tests
