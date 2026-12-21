import research.T7
import research.T8
import research.Transform
import Tests.K9

namespace Research.Transform.Tests
open K76 K81 K81.Ticket K81.Tests K9.Tests K84 K70.Rights
def implementation := ticket start
def twice := compose (identity publicSpec) implementation.2
example : twice.rel publicSpec.start () initial := twice.init

def inc : Realization (pure (Nat → Nat) (fun f => ∀ n, f n = n+1)) :=
  ⟨Nat.succ,⟨fun _ => rfl⟩⟩
example : inc.1 42 = 43 := rfl

def second : Key := {k with address := 17}
def pair : PairState := ⟨initial.world,k,second⟩
theorem apart : joint spare pair := by
  intro u j
  by_cases a : u = k
  · subst u; exact ⟨by decide +revert,fun _ => rfl⟩
  by_cases b : u = second
  · subst u; exact ⟨by decide +revert,fun _ => rfl⟩
  · simp [pair,Shares.add,Shares.full,a,b,spare,Shares.empty]
example : joint spare ([true,false,false,true].foldl act pair) :=
  interleave spare pair apart _

open K71 K72 K74.State
def build (a : Nat) := fromLink (Link.pipeline firstOK a)
example (a : Nat) : Link.binary primary (recovery a) (emit (erase (retryOK a).1)) := by
  exact ((build a).apply ⟨_,⟨strictSingle a⟩⟩).2.down
example : ¬Link.binary primary (exactlyOnce k.address) (emit (erase (retryOK k.address).1)) :=
  Link.noUpgrade firstOK k

def good := K81.lower (translate fresh) (retry 0 1)
theorem gated : T8.checked good = some (T8.emit good) := by
  simp [T8.checked,good,auditRetry]
example : T8.exec allow (T8.emit good) initial =
    some ([none,some false,none,some true],⟨.spent,.accepted⟩,
      settle (take (settle (take initial) false)) true) := rfl
example : T8.checked (K81.lower (translate T8.forged) (retry 0 1)) = none := rfl
example : T8.emit (K81.lower (translate T8.forged) (retry 0 1)) = T8.emit good := rfl
end Research.Transform.Tests
