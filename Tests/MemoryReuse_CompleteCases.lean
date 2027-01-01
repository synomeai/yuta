import Tests.MemoryReuse_GenericCases
import Yuta.Ownership_MemoryReuse_Complete
import Tests.MemoryReuse_TypedMiss
import Yuta.Ownership_MemoryReuse_Miss
namespace Yuta.Memory.Complete
open Model
def typed := Sized.Miss.prog
def nested := Sized.VMMiss.prog
theorem typed_done : run 9 (init typed) = .done [none,none,some ⟨.node "Bit" 1,[],none⟩] (.ptr 2) := rfl
theorem haltT : Stops (init typed) := ⟨9,_,_,typed_done⟩
theorem haltN : Stops (init nested) := ⟨12,_,_,rfl⟩

private theorem snapshot (n : Nat) : ∃ i : Fin 10, atStep typed n = atStep typed i.val := by
  by_cases small : n < 10
  · exact ⟨⟨n,small⟩,rfl⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ n by omega)
  refine ⟨⟨9,by decide⟩,?_⟩
  change heapOf (run (9+k) (init typed)) = heapOf (run 9 (init typed))
  rw [run_add,typed_done,runDone]

-- Peak live boxes differ from both the final count and the address range.
#guard peak (trace typed haltT) liveBoxes == 2
#guard peak (trace typed haltT) List.length == 3
#guard liveBoxes (atStep typed 12) == 1
#guard peak (trace nested haltN) liveBoxes == 3
#guard peak (trace nested haltN) List.length == 4
theorem typed_peak : peak (trace typed haltT) liveBoxes = 2 := by
  refine Nat.le_antisymm (Nat.le_of_not_gt ?_) ((peak_iff ..).mpr ⟨2,by decide⟩)
  intro h
  obtain ⟨n,le⟩ := (peak_iff typed haltT liveBoxes 3).mp h
  obtain ⟨i,eq⟩ := snapshot n
  rw [eq] at le
  exact (by decide : ∀ i : Fin 10, ¬ 3 ≤ liveBoxes (atStep typed i.val)) i le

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
    obtain ⟨k,eq⟩ := snapshot n
    rw [eq]
    clear eq
    revert k
    rcases c with rfl | rfl <;> unfold live <;> decide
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
