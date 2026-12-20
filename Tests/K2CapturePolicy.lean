import research.CapturePolicy
import Tests.K2Adversarial

namespace Yuta.K2.Tests.Policy
open Resources Probes Mixed

def accepts (t : Term 0) := (Probe.check 12 false .nil t).isSome
def lostCases := choices.filter fun c => accepts (left c) && !accepts (right c)
def gained := choices.filter fun c => !accepted (right c) && accepts (right c)
def leftGain := choices.filter fun c => !accepted (left c) && accepts (left c)
def policyStack (ks : List Calls) :=
  let expected := ks.all (· == .once)
  ((Probe.check 16 false env (layers ks (closure .once))).isSome == expected) &&
  ((Probe.check 16 false ticket (layers ks (capturedTicket .once))).isSome == expected)

#guard (choices.filter fun c => accepts (left c)).length == 6
#guard lostCases.isEmpty && leftGain.isEmpty
-- Eight parameter tuples collapse to a single syntactic right hand side.
#guard gained.length == 8
#guard gained.all fun c => right c == after
#guard stacks.all policyStack
#guard losses.all fun c =>
  [false,true].all fun phase =>
    Probe.compile 12 phase .nil (left c) == some rid &&
    Probe.compile 12 phase .nil (right c) == some rid

-- Keep the demand of an escaping ghost reference, even though its local
-- capture is now allowed. The outer binder and the context each block it.
def escaping : Term 1 := .lam .many .reuse U (.var 1)
def escapeClosed : Term 0 := .lam .many .ghostReuse U escaping
#guard (Probe.scan 8 false types escaping).isSome
#guard (Probe.scan 8 true types escaping).isNone
#guard (Probe.check 8 false types escaping).isNone
#guard (Probe.check 8 false .nil escapeClosed).isNone
#guard (Probe.compile 8 false .nil escapeClosed).isNone
#guard (Probe.check 8 false ticket leak).isNone
#guard (Probe.check 8 false ticket twice).isNone
#guard (Probe.check 8 false env (sub mergeFns composeBody)).isNone
#guard (Probe.check 8 false .nil promote).isNone
#guard (Probe.check 8 false env (wrap .many)).isNone
#guard (Probe.check 8 false env (wrapped .many)).isNone
#guard (Probe.check 8 false typeSlot (tagged indexRedex)).isSome
#guard (Probe.check 8 false typeSlot (tagged (wk sharedTy))).isSome
#guard (Probe.compile 8 false .nil liveFirst).bind (Conv.Code.run 1) == some rid

-- The enclosing argument is erased but must be consumed once.
-- A many closure turning a linear ticket into a shared value stays illegal.
def hiddenEnv (k : Calls) : Ctx 2 :=
  .bind (.bind .nil .reuse (.pi .many .erased (fn k) U)) .erased U
def consumeHidden (k : Calls) : Term 2 :=
  .app (.var 1) (.lam k .reuse U (.var 1))
#guard (Conv.infer 8 (hiddenEnv .many) (consumeHidden .many)).isSome
#guard (Probe.check 8 false (hiddenEnv .many) (consumeHidden .many)).isNone
#guard (Probe.check 8 false (hiddenEnv .once) (consumeHidden .once)).isSome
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
#guard (Probe.check 8 false .nil loseLinear).isNone
#guard (Probe.check 8 false .nil (reduce 8 loseLinear)).isSome

end Yuta.K2.Tests.Policy
