namespace Yuta.K97.Ledger

-- A single outstanding transfer. Prefix and suffix are arbitrary frames.
structure State where
  accounts : List Nat
  pending : Option Nat

def total (s : State) := s.accounts.sum + s.pending.getD 0

inductive Step : State → State → Prop where
  | withdraw (l r : List Nat) (rest n : Nat) :
      Step ⟨l ++ (rest+n) :: r,none⟩ ⟨l ++ rest :: r,some n⟩
  | deposit (l r : List Nat) (x n : Nat) :
      Step ⟨l ++ x :: r,some n⟩ ⟨l ++ (x+n) :: r,none⟩
  | refuse (s : State) : Step s s

theorem conserved {s t} (h : Step s t) : total s = total t := by
  cases h <;> simp [total,List.sum_append] <;> omega

inductive Path : State → State → Prop where
  | start (s) : Path s s
  | next {s t u} : Path s t → Step t u → Path s u

theorem invariant {s t} (h : Path s t) : total s = total t := by
  induction h with
  | start => rfl
  | next _ e ih => exact ih.trans (conserved e)

theorem settled {xs ys} (h : Path ⟨xs,none⟩ ⟨ys,none⟩) : xs.sum = ys.sum := by
  simpa [total] using invariant h

-- Retaining a spent token cannot be a legal transition.
theorem replayImpossible (l r : List Nat) (x n : Nat) (pos : 0 < n) :
    ¬ Step ⟨l ++ x :: r,some n⟩ ⟨l ++ (x+n) :: r,some n⟩ := by
  intro e
  have k := conserved e
  simp [total,List.sum_append] at k
  omega

end Yuta.K97.Ledger
