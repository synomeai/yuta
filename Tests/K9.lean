import research.K9
import research.K83
import Tests.K81

namespace Research.K9.Tests
open K81 K81.Ticket K81.Tests K76.Shares K84 K85 K70.Rights
def k : Key := ⟨3,42,5,7⟩
def initial : Ledger := ⟨fun a => {k with address := a}, k, 1,0,0⟩
def spare : Part 1 := empty
theorem start : Inv spare (.boundary (.held 0)) initial := by
  refine ⟨rfl,?_⟩
  intro u j
  by_cases h : u = k
  · subst u
    exact ⟨Nat.le_refl _,fun _ => rfl⟩
  · simp [initial,add,full,spare,empty,h]

def allow (m : Nat) := decide (m = 1)
theorem done :
    ∃ tr final, K76.run (vm Receipt allow) (lower (translate fresh) (retry 0 1)) initial =
      some (tr,⟨.spent,.accepted⟩,final) ∧ tr.filterMap id = [false,true] ∧
      Inv spare (.boundary .spent) final ∧ final.key.address = 42 ∧ final.key.epoch = 9 := by
  refine ⟨[none,some false,none,some true],settle (take (settle (take initial) false)) true,
    rfl,rfl,?_,rfl,rfl⟩
  exact finish (hold (finish (hold start) false)) true

example : Safe spare (init initial) := start
example (t : Nat) : Safe spare (run (init initial) (fun _ => none) t) :=
  prefixes (init initial) (fun _ => none) (f := spare) start t
example : ¬ Inv spare (.pending 0) initial := by
  intro h
  have z := h.1
  contradiction
end Research.K9.Tests
