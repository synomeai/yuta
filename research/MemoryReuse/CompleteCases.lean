import research.MemoryReuse.GenericCases
import research.MemoryReuse.Complete
import research.MemoryReuse.TypedMiss
import research.MemoryReuse.Miss
namespace Yuta.Memory.Complete
open Model
def typed := Sized.Miss.prog
def nested := Sized.VMMiss.prog
theorem haltT : Stops (init typed) := by exact ⟨12,_,_,rfl⟩
theorem haltN : Stops (init nested) := by exact ⟨12,_,_,rfl⟩
#eval analyze typed haltT
#eval analyze nested haltN
#guard (analyze typed haltT).contains (1,2)
#guard (analyze nested haltN).contains (2,3)
#guard !(analyze typed haltT).contains (0,1)
#guard !(analyze nested haltN).contains (1,3)

/-- Pairwise opportunities with a common target need not compose. -/
theorem conflict :
    Feasible typed 0 2 ∧ Feasible typed 1 2 ∧
    ¬ ∃ pos : Nat → Nat, pos 0 = pos 2 ∧ pos 1 = pos 2 ∧
      ∀ n, unique (atStep typed n) pos := by
  have f (i : Nat) (c : i = 0 ∨ i = 1) : Feasible typed i 2 := by
    have lt : i < 2 := by omega
    refine ⟨lt,⟨2,?_⟩,⟨6,rfl⟩,merge i 2,by simp [merge,Nat.ne_of_lt lt],fun n => ?_⟩
    · rcases c with rfl | rfl <;> rfl
    suffices ¬ (live (atStep typed n) i ∧ live (atStep typed n) 2) ∧
        size (atStep typed n) 2 = 0 from
      ⟨unique_merge this.1,2,by rw [this.2]; exact Nat.zero_le _⟩
    rcases n with _|_|_|_|_|_|_|_|_|_|_|_|n
    rotate_left 12
    ·
      unfold atStep
      rw [show n+1+1+1+1+1+1+1+1+1+1+1+1 = 12+n by omega,run_add,show run 12 (init typed) = .done [none,none,some ⟨.node "Bit" 1,[],none⟩] (.ptr 2) from rfl,runDone]
      rcases c with rfl | rfl <;> unfold live <;> decide
    all_goals rcases c with rfl | rfl <;> unfold live <;> decide
  refine ⟨f 0 (.inl rfl),f 1 (.inr rfl),?_⟩
  rintro ⟨pos,a,b,h⟩
  exact Nat.zero_ne_one (h 2 0 1 rfl rfl (a.trans b.symm))

open Recycling.Cases
#guard analyze list ⟨6,_,_,rfl⟩ == [(2,3)]
#guard analyze tree ⟨7,_,_,rfl⟩ == [(2,3)]
#guard analyze queue ⟨8,_,_,rfl⟩ == [(3,4)]
#guard analyze growing ⟨8,_,_,rfl⟩ == []
#guard analyze erased ⟨8,_,_,rfl⟩ == [(1,2)]
#print axioms conflict
end Yuta.Memory.Complete
