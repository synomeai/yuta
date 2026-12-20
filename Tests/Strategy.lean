import Tests.K3Head
import Tests.K3Boundaries
import research.Strategy

namespace Yuta.K2.Tests.Strategy
open Conv Conv.Strategy Resources Head Mixed

def applied : Term 0 := .app hidden (.univ 0)
def old (t : Term 0) := (Conv.check 8 .nil t).map Prod.snd
def cbv := fun t => generate .value 8 .nil t
def wrapper : Code 0 := .lam (.app (.lam (.var 0)) (.lam (.var 0)))

-- Same successful legacy plan, different arities required by the strict ABI.
theorem collision : ∀ backend : Option (Plan 0) → Option (Code 0),
    ¬ (∀ t, backend (old t) = cbv t) := by
  intro backend h
  have a := h hidden
  rw [show old hidden = old applied from rfl,h applied] at a
  have bad : some (.app wrapper rid) = some wrapper := a
  contradiction

#guard cbv hidden == some wrapper
#guard cbv applied == some (.app wrapper rid)
#guard (cbv applied).bind (strictRun 2) == some rid
#guard (cbv mixed).bind (strictRun 2) == some rid
#guard (generate .name 8 .nil mixed).bind (Code.run 1) == some rid
#guard cbv Boundaries.noCode == none

-- A nested argument must evaluate before the outer application under CBV.
def argWork : Term 0 := .app (.lam .once .linear onceTy (.var 0)) pass
#guard cbv argWork == some (.app rid (.app rid rid))
-- A discarded live argument: strictness is observable in the step count.
def discardLive : Term 0 := .app (.lam .once .reuse (funTy .many) (wk idOnce))
  (.app (.lam .once .linear (funTy .many) (.var 0)) (.lam .many .linear (.univ 0) (.var 0)))
#guard (cbv discardLive).bind (strictRun 1) == none
#guard (cbv discardLive).bind (strictRun 2) == some rid
#guard (generate .name 8 .nil discardLive).bind (Code.run 1) == some rid

-- Identical function and variable modes, different domain annotations
-- on the provider. One call is removed and the other retained.
def call : Term 2 := .app (.var 1) (.var 0)
def inputs (b : Mode) := Ctx.bind (.bind .nil .linear (.pi .once b onceTy (wk onceTy))) .linear (wk onceTy)
example : modes (inputs .linear) = modes (inputs .erased) := rfl
#guard (Conv.infer 8 (inputs .erased) call).isSome
#guard (Conv.check 8 (inputs .erased) call).isNone
#guard (Conv.check 8 (inputs .linear) call).isSome
example : runtime (lo .erased) = runtime 0 ∧ lo .erased ≠ 0 := by
  refine ⟨rfl,fun h => ?_⟩
  have bad : (1 : Yuta.K1.Q) = 0 := congrArg (fun d : Yuta.K1.D => d.get 0) h
  contradiction

end Yuta.K2.Tests.Strategy
