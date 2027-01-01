import Std

namespace Yuta.CopyDrop

/-- Least family closed under serial and parallel composition. -/
inductive Generated (c d : Prop) : Nat → Nat → Prop
  | ident (n) : Generated c d n n
  | copy : c → Generated c d 1 2
  | drop : d → Generated c d 1 0
  | seq {i j k} : Generated c d i j → Generated c d j k → Generated c d i k
  | par {i j k l} : Generated c d i j → Generated c d k l → Generated c d (i+k) (j+l)

/-- Counts change only by permitted operations. Conversely, excess
inputs can be discarded and any positive supply can be enlarged by copying. -/
theorem generatedCounts (c d : Prop) (i j : Nat) :
    Generated c d i j ↔ (d ∨ i ≤ j) ∧ (c ∨ j ≤ i) ∧ (i = 0 → j = 0) := by
  constructor
  · intro h
    induction h <;> grind
  · rintro ⟨down,up,zero⟩
    rcases Nat.lt_trichotomy i j with lt|rfl|gt
    · have copy := Generated.copy (d := d) (up.resolve_right (by omega))
      have pos : 0 < i := by omega
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      have grow (n : Nat) : Generated c d (k+1) (k+1+n) := by
        induction n with
        | zero => exact .ident _
        | succ n ih => exact .seq ih (by
            rw [Nat.add_succ (k+1) n, Nat.add_right_comm k 1 n]
            exact .par (.ident (k+n)) copy)
      simpa [Nat.add_sub_of_le (Nat.le_of_lt lt)] using grow (j-(k+1))
    · exact .ident _
    · have drop := Generated.drop (c := c) (down.resolve_right (by omega))
      have reduce (n : Nat) : Generated c d (j+n) j := by
        induction n with
        | zero => exact .ident _
        | succ n ih => exact .par ih drop
      simpa [Nat.add_sub_of_le (Nat.le_of_lt gt)] using reduce (i-j)

theorem exactGenerated (c d : Prop) (n : Nat) :
    Generated c d 1 n ↔ (n = 0 ∧ d) ∨ n = 1 ∨ (2 ≤ n ∧ c) := by
  rw [generatedCounts]
  grind

end Yuta.CopyDrop
