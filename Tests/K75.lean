import research.K75Family
import research.K75

namespace Research.K75.Tests
open Yuta.K7 K70.Borrow
example : infer .nil closeTy = some (.univ 2) := rfl
example : infer ownerCtx (closeResult true) = some closeTy := rfl
example : infer loanCtx (closeResult false) = some closeTy := rfl
#guard (compile 20 ownerCtx (closeResult true)).isSome
#guard (compile 20 loanCtx (closeResult false)).isSome
#guard (infer env (blocked true)).isSome
#guard (check 20 env (blocked true)).isNone
#guard (check 20 env (blocked false)).isNone
#guard (check 20 ownerCtx largeHandler).isNone
#guard (check 20 ownerCtx (.app (closeResult true) key)).isSome
example : (check 20 points (reflAt (.var 1))).map Prod.fst = some (eqTy (.var 1) (.var 1)) := rfl
example : (check 20 evidence symm).map Prod.fst = some (eqTy (.var 1) (.var 2)) := rfl
example : (check 20 chain trans).map Prod.fst = some (eqTy (.var 4) (.var 1)) := rfl
#guard (check 20 evidence (.app (.var 0) largeFamily)).isNone
#guard (infer selector leak).isSome
#guard (check 20 selector leak).isNone
end Research.K75.Tests

namespace Research.K75.Tests
open Family Usage K6.Branch K72 K71
def responseTree := fromPlan (recover 3)
#guard check (budget .linear) (costs (fun _ => 1) responseTree)
#guard !check (budget .linear) (visitAll .linear responseTree)
#guard !check (budget .erased) (visitAll .erased responseTree)
#guard !check (budget .erased) (.alt (bill .erased) noneUsed)
#guard !check (budget .linear) (.seq (bill .linear) (.alt (bill .linear) (bill .linear)))
#guard check (budget .reuse) (visitAll .reuse responseTree)
#guard (drive primary.run (closeOnZero 3) ⟨3,.loan,0⟩).result = .owned
#guard (drive secondary.run (closeOnZero 3) (3,some true,1)).result = .loan
#guard (drive secondary.run (closeOnZero 4) (3,some true,0)).log = [(.peek,4,none)]
end Research.K75.Tests

namespace Research.K75.Tests
open Yuta.K7 K70.Borrow
def largePred : Term n := .pi .many .reuse key (.univ 1)
def liftedEq (x y : Term n) : Term n :=
  .pi .many .reuse largePred (arrow (.app (.var 0) (wk x)) (.app (.var 0) (wk y)))
def liftedEvidence := Ctx.bind points .reuse (liftedEq (.var 1) (.var 0))
#guard (check 20 liftedEvidence (.app (.var 0) largeFamily)).isSome
example : infer points (eqTy (.var 1) (.var 0)) = some (.univ 1) := rfl
example : infer points (liftedEq (.var 1) (.var 0)) = some (.univ 2) := rfl

-- A hidden proof used twice is still a double spend if its binder is linear.
def twice : Term 1 := .pack (.sigma .erased .erased key key) (.var 0) (.var 0)
#guard (check 16 (.bind .nil .erased key) twice).isNone
#guard (check 16 (.bind .nil .ghostReuse key) twice).isSome
end Research.K75.Tests
