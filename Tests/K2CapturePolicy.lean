import research.CapturePolicy
import Tests.K2Adversarial

namespace Yuta.K2.Tests.Policy
open Resources Probes Mixed

def accepts (t : Term 0) := (Conv.check 12 .nil t).isSome
def lostCases := choices.filter fun c => accepts (left c) && !accepts (right c)
def gained := choices.filter fun c => !accepted (right c) && accepts (right c)
def leftGain := choices.filter fun c => !accepted (left c) && accepts (left c)
def policyStack (ks : List Calls) :=
  let expected := ks.all (· == .once)
  ((Conv.check 16 env (layers ks (closure .once))).isSome == expected) &&
  ((Conv.check 16 ticket (layers ks (capturedTicket .once))).isSome == expected)

#guard (choices.filter fun c => accepts (left c)).length == 6
#guard lostCases.isEmpty && leftGain.isEmpty
-- Eight parameter tuples collapse to a single syntactic right hand side.
#guard gained.length == 8
#guard gained.all fun c => right c == after
#guard stacks.all policyStack
-- Successful projection witnesses the integrated judgment at every step.
theorem restored (t : Term 0) (h : t = before ∨ t = after ∨ t = last) :
    Conv.compile 8 .nil t = some rid ∧ ∃ A p, Conv.Accepted .nil t A p := by
  have e : Conv.compile 8 .nil t = some rid := by
    rcases h with rfl|rfl|rfl <;> rfl
  obtain ⟨A,p,ok,_⟩ := Conv.compileSound e
  exact ⟨e,A,p,ok⟩

#guard (K2.check .nil after).isSome
#guard losses.all fun c =>
  Conv.compile 12 .nil (left c) == some rid &&
  Conv.compile 12 .nil (right c) == some rid
#guard losses.all fun c =>
  [false,true].all fun phase =>
    Probe.compile 12 phase .nil (left c) == some rid &&
    Probe.compile 12 phase .nil (right c) == some rid

-- Keep the demand of an escaping ghost reference, even though its local
-- capture is now allowed. The outer binder and the context each block it.
def escaping : Term 1 := .lam .many .reuse U (.var 1)
def escapeClosed : Term 0 := .lam .many .ghostReuse U escaping
#guard (Conv.scan 8 types escaping).isSome
#guard (Probe.scan 8 true types escaping).isNone
#guard (Conv.check 8 types escaping).isNone
#guard (K2.check .nil escapeClosed).isNone
#guard (Conv.check 8 .nil escapeClosed).isNone
#guard (Conv.compile 8 .nil escapeClosed).isNone
#guard (Conv.check 8 ticket leak).isNone
#guard (Conv.check 8 ticket twice).isNone
#guard (Conv.check 8 env (sub mergeFns composeBody)).isNone
#guard (Conv.check 8 .nil promote).isNone
#guard (Conv.check 8 env (wrap .many)).isNone
#guard (Conv.check 8 env (wrapped .many)).isNone
#guard (Conv.check 8 typeSlot (tagged indexRedex)).isSome
#guard (Conv.check 8 typeSlot (tagged (wk sharedTy))).isSome
#guard (Conv.compile 8 .nil liveFirst).bind (Conv.Code.run 1) == some rid

-- The enclosing argument is erased but must be consumed once.
-- A many closure turning a linear ticket into a shared value stays illegal.
def hiddenEnv (k : Calls) : Ctx 2 :=
  .bind (.bind .nil .reuse (.pi .many .erased (fn k) U)) .erased U
def consumeHidden (k : Calls) : Term 2 :=
  .app (.var 1) (.lam k .reuse U (.var 1))
#guard (Conv.infer 8 (hiddenEnv .many) (consumeHidden .many)).isSome
#guard (Conv.check 8 (hiddenEnv .many) (consumeHidden .many)).isNone
#guard (Conv.check 8 (hiddenEnv .once) (consumeHidden .once)).isSome
-- Without the closure check, even the full outer budget would pass.
example : OK (modes (hiddenEnv .many))
    (combine .erased (K1.basis 1) (K1.basis 0)) := by
  constructor <;> intro i c <;>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> decide

-- Normalizing first changes the source contract check.
def loseLinear : Term 0 :=
  .lam .once .linear U (.app (.lam .once .linear U (.var 1)) (.var 0))
example : Step loseLinear idOnce := .bodyLam .beta
#guard (Conv.infer 8 .nil loseLinear).isSome
#guard (Conv.check 8 .nil loseLinear).isNone
#guard (Conv.check 8 .nil (reduce 8 loseLinear)).isSome

end Yuta.K2.Tests.Policy
