import YutaCheck.Check
import Tests.CoreIntegration

namespace YutaCheck.Tests
open YutaCore YutaUsage YutaCore.UsageTests

def fails (r : Result (Plan n)) (f : Fault) : Bool :=
  match r with
  | .error (.rejected c) => decide (c = f)
  | _ => false

-- Derive acceptance from executable checks with no manually supplied derivation.
example : Accepted .nil polyId idTy (.lam .index (.lam lin (.var 0))) :=
  sound (fuel := 0) (by rfl)
example : Accepted env applied (.univ 0) plan := sound (fuel := 0) (by rfl)
example : Accepted pairEnv repack sigTy repackPlan := sound (fuel := 0) (by rfl)
example : Accepted .nil YutaCore.Tests.repack sigTy
    (.split .index lin (.pack .index lin .missing .missing) (.pack .index lin .missing (.var 0))) :=
  sound (fuel := 0) (by rfl)

#guard fails (check 2 YutaCore.Tests.badCtx (.var 0) (wk YutaCore.Tests.notType)) .universe
#guard fails (check 2 .nil (.univ 0) YutaCore.Tests.hidden) .mismatch
#guard fails (check 0 .nil dropArg (.pi .once lin (.univ 0) (.univ 1))) .binder
#guard fails (check 0 (one lin) duplicate two) .budget
#guard fails (check 0 (one gone) twice erasedPair) .budget
#guard fails (check 0 (one lin) (closure .many) (.pi .many .index (.univ 0) (.univ 0))) .capture
#guard fails (check 0 .nil (.lam .once gone (.univ 0) (.var 0))
  (.pi .once gone (.univ 0) (.univ 0))) .binder
#guard fails (check 0 .nil (.app (.univ 0) (.univ 0)) (.univ 0)) .function
#guard fails (check 0 .nil (.pack (.univ 0) (.univ 0) (.univ 0)) (.univ 0)) .pair
#guard fails (check 0 .nil polyId (.pi .once .index (.univ 0) (.pi .once lin (.var 0) (.var 1)))) .mismatch

-- A non-shareable binder in a type under an index still needs validation.
def onceTy : Term n := .pi .once lin (.univ 0) (.univ 0)
def badIndex : Term 0 := .pi .once .index (.pi .once shared onceTy (.univ 0)) (.univ 0)
#guard fails (check 0 .nil badIndex (.univ 1)) .sharing

-- This beta is needed *inside* inference, before the outer signature comparison.
def alias : Term n := .app (.lam .once .index (.univ 1) (.var 0)) (.univ 0)
def withAlias := Ctx.bind .nil lin (.pi .once lin alias (.univ 0))
def useAlias : Term 1 := .lam .once lin (.univ 0) (.app (.var 1) (.var 0))
example : check 0 withAlias useAlias onceTy = .error .unknown := by rfl
example : check 1 withAlias useAlias onceTy = .ok (.lam lin (.app lin (.var 1) (.var 0))) := by rfl

-- A budget increase can instead expose a real mismatch.
def badAlias := Ctx.bind .nil lin (.pi .once lin alias (.univ 1))
example : check 0 badAlias useAlias onceTy = .error .unknown := by rfl
#guard fails (check 1 badAlias useAlias onceTy) .mismatch

-- Opening a pair also needs a contraction, even in a type.
def pairTy : Term 0 := .split YutaCore.Tests.packed (.univ 2) (.var 1)
example : check 0 .nil (.univ 0) pairTy = .error .unknown := by rfl
example : check 1 .nil (.univ 0) pairTy = .ok .missing := by rfl

end YutaCheck.Tests
