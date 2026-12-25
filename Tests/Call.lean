import Tests.Contracts

/-! Direct kernel checks, without the experimental M0-H12 witnesses. -/
namespace Tests.Call
open Yuta Yuta.Check Yuta.Expr Tests.Sigma Tests.Contracts Tests.Boundaries

-- All four forms use the original expected contract. No change of term.
#guard [betaBefore, betaAfter, splitBefore, splitAfter].all fun e =>
  result (check .run e (contract .linear)) == none
example : Typing.Closed .run betaAfter (contract .linear) :=
  check_sound (depth := 32) (by rfl)
#guard result (check .run varSource varTarget) == none
#guard result (check .run appSource (appTy once)) == none
#guard result (check .run betaAfter (pi .linear live natTy once)) == none

-- Limit the supplied function at a linear argument or the first field.
def takeOnce := lam lin once (.var 0)
#guard result (check .run (app takeOnce ident) once) == none
#guard result (check .run (app takeOnce ident) many) == some .mismatch
def packed := sigma lin lin once once
#guard result (check .run (pair packed ident ident) packed) == none
example : Typing.Closed .run (boxedProducer (.var 0)) boxedTy :=
  check_sound (depth := 32) (by rfl)

-- An opaque function returning a function may itself be restricted,
-- but we cannot silently change the contract inside its result.
def giveFactory := lam live factory (.var 0)
#guard result (check .run giveFactory (arr live factory (pi .linear live natTy many))) == none
#guard result (check .run giveFactory (arr live factory (arr live natTy once))) == some .mismatch
-- Neither an entire package nor a higher-order domain can be rewritten.
def packedMany := sigma lin lin many many
#guard result (check .run (pair packedMany ident ident) packed) == some .mismatch
#guard result (check .run callTwice unsafeTy) == some .mismatch
#guard result (check .run takeOnce (arr lin many once)) == some .mismatch
#guard result (check .run (lam lin many (.var 0)) (arr lin once many)) == some .mismatch

-- Changing the parameter is not changing the number of calls.
#guard [lin, ghost, token].all fun b =>
  result (check .run ident (pi .linear b natTy natTy)) == some .mismatch
#guard result (check .run ident (pi .linear live natTy many)) == some .mismatch
#guard result (check .proof ident once) == some .mismatch
#guard result (check .index ident once) == some .mismatch

-- A linear consumer cannot be promoted. An invalid source still has
-- to pay its captured obligation even when the expected function is linear.
def ignore := lam lin natTy ident
#guard result (check .run ignore (arr lin natTy once)) == some .usage
#guard result (check .run (lam lin once (.var 0)) (arr lin once many)) == some .mismatch
#guard result (check .run (app (lam live (arr live natTy once) (.var 0))
  (lam live natTy ident)) (arr live natTy once)) == some .mismatch
end Tests.Call
