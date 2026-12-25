import YutaCheck.Check
import research.ST.Trials

namespace StateReview.Kernel
open YutaCore YutaUsage YutaCheck

-- Γ = S : Type, R : Type, initial : S, f g : S ⊸ (S ⊗ R).
-- Only the indices S and R may be referenced freely in types.
def lin := Mode.pass .linear
def tensor (s r : Term n) : Term n := .sigma lin lin s (wk r)
def stepTy : Term 3 := .pi .once lin (.var 2) (tensor (.var 3) (.var 2))
def ctx : Ctx 5 :=
  .bind (.bind (.bind (.bind (.bind .nil .index (.univ 0)) .index (.univ 0))
    lin (.var 1)) lin stepTy) lin (wk stepTy)

def returns : Term 5 := tensor (.var 4) (tensor (.var 3) (.var 3))
def first : Term 5 := .app (.var 1) (.var 2)
-- Under split, index 1 denotes the new state and index 0 the reply.
def stitch (s : Term 7) (x y : Term 9) : Term 5 :=
  .split first (wk returns)
    (.split (.app (.var 2) s) (wk (wk (wk returns)))
      (.pack (wk (wk (wk (wk returns)))) (.var 1)
        (.pack (tensor (.var 7) (.var 7)) x y)))

def program := stitch (.var 1) (.var 2) (.var 0)
def schedule : Plan 5 :=
  .split lin lin (.app lin (.var 1) (.var 2))
    (.split lin lin (.app lin (.var 2) (.var 1))
      (.pack lin lin (.var 1) (.pack lin lin (.var 2) (.var 0))))

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem checked : Accepted ctx program returns schedule :=
  sound (fuel := 2) (by rfl)

def bad (t : Term 5) (why : Fault) :=
  match check 2 ctx t returns with
  | .error (.rejected f) => decide (why = f)
  | _ => false

-- Reusing the original state, treating the reply as state, duplicating a reply.
#guard bad (stitch (.var 4) (.var 2) (.var 0)) .binder
#guard bad (stitch (.var 0) (.var 2) (.var 0)) .mismatch
#guard bad (stitch (.var 1) (.var 0) (.var 0)) .binder

-- Swapping replies remains well typed. FIFO observations are an extra contract.
example : Accepted ctx (stitch (.var 1) (.var 0) (.var 2)) returns
    (.split lin lin (.app lin (.var 1) (.var 2))
      (.split lin lin (.app lin (.var 2) (.var 1))
        (.pack lin lin (.var 1) (.pack lin lin (.var 0) (.var 2))))) :=
  sound (fuel := 2) (by rfl)
end StateReview.Kernel

namespace StateReview.Kernel
open YutaCore YutaUsage YutaCheck
-- The next representation is existentially chosen. Open it, retain its type
-- dependency, and move the payload. Its type name has no execution plan.
def hidden : Term n := .sigma .index lin (.univ 0) (.var 0)
def packageCtx := Ctx.bind .nil lin (hidden (n := 0))
def forward : Term 1 :=
  .split (.var 0) hidden (.pack hidden (.var 1) (.var 0))
theorem abstractForward : Accepted packageCtx forward hidden
    (.split .index lin (.var 0) (.pack .index lin .missing (.var 0))) :=
  sound (fuel := 2) (by rfl)

-- The response is demanded as runtime data. A ghost variable cannot supply it.
def escape : Term 0 := .lam .once (.pass .erased) (.univ 0) (.var 0)
example : check 2 .nil escape (.pi .once (.pass .erased) (.univ 0) (.univ 0)) =
    .error (.rejected .binder) := by rfl
end StateReview.Kernel
