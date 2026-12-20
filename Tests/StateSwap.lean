import research.StateSwap

namespace Research.StateSwap.Tests
open Worlds Ownership

def req (rev val : Nat) : Request := ⟨demo,rev,7,0,val⟩
def start := load initialState

-- The client retries after rejection with the actual returned revision.
def adaptive : Client :=
  .ask (.store (req 0 11)) fun
    | .stored v => .ask (.store (req 0 99)) fun
        | .denied => .ask (.store (req v 22)) fun
          | .stored w => .ask (.read (req w 0)) fun _ => .done
          | _ => .done
        | _ => .done
    | _ => .done

def answers (xs : Log) := xs.map Prod.snd
def expected : List Reply := [.stored 1,.denied,.stored 2,.seen (some 22)]
#guard answers (run direct adaptive initialState).1 == expected
#guard answers (run journal adaptive start).1 == expected
#guard (run journal adaptive start).2.pending == [(7,22),(7,11)]
#guard ((run journal adaptive start).2.base 7).value == some 0

-- Resetting a revision after materializing the same contents re-enables
-- a stale request. Reusing an old generation or a foreign world fails.
def live := (run journal adaptive start).2
def reset : Journal demo := { load (view live) with rev := 0 }
example : (view live).heap = (view reset).heap := rfl
example : live.held = reset.held := rfl
#guard (journal live (.store (req 0 99))).1 == .denied
#guard (journal reset (.store (req 0 99))).1 == .stored 1
#guard (journal live (.read { req 2 0 with gen := 1 })).1 == .denied
#guard (journal live (.store { req 2 1 with target := ⟨0,1⟩ })).1 == .denied
#guard (journal live (.read { req 2 0 with addr := 8 })).1 == .denied

def lost : Journal demo := { live with held := noneHeld }
example : (view live).heap = (view lost).heap ∧ live.rev = lost.rev := ⟨rfl,rfl⟩
#guard (journal live (.read (req 2 0))).1 == .seen (some 22)
#guard (journal lost (.read (req 2 0))).1 == .denied

-- A pending write can be observed after switching back to direct execution.
#guard (direct (view live) (.read (req 2 0))).1 == .seen (some 22)
#guard (direct initialState (.store (req 0 11))).1 == .stored 1

-- Two successive owners are valid, simultaneous assignment is not.
example : ¬ (∃ both, Sep (Own 7 0) (Own 7 0) both) := by
  rw [compatible]
  simp

-- One ticket moves between two components in the same world.
-- Each check below uses the current rights map of the issuing component.
def sender : State demo := { initialState with held := put initialState.held 7 none }
def receiver : State demo := { initialState with held := put noneHeld 7 (some 0) }
#guard (direct sender (.store (req 0 17))).1 == .denied
#guard (direct receiver (.store (req 0 17))).1 == .stored 1

-- A store accepted using only the revision cannot be justified when
-- the generation has changed at the same address.
def renewed : State demo := ⟨0,put empty 7 ⟨1,some 0⟩,ticket 7 1⟩
#guard (journal (load renewed) (.store (req 0 17))).1 == .denied
#guard (journal (load renewed) (.store { req 0 17 with gen := 1 })).1 == .stored 1

end Research.StateSwap.Tests
