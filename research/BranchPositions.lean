import research.EnvironmentJudgment

namespace Yuta.Metatheory
open Yuta.Term Yuta.Term.Expr

-- The slot used by each branch is the newest value of that field:
-- a retained value, or a recursive result above the erased original.
def positions (prev : List Expr) : List Bool → List Expr
  | [] => prev
  | b :: bs => positions (prev.map (lift (if b then 2 else 1)) ++ [.var 0]) bs

theorem growPositions {id m s fs bits out} (h : grow id m s fs bits = .ok out) :
    out.slots = positions s.slots bits := by
  induction fs generalizing s bits with
  | nil => cases bits <;> simp_all [grow,positions]
  | cons a fs ih =>
    cases bits with
    | nil => simp [grow] at h
    | cons b bs =>
      cases b with
      | false => rw [grow] at h; have hw := ih h; exact hw
      | true =>
        cases a with
        | stored => simp [grow] at h
        | child => rw [grow] at h; have hw := ih h; exact hw

theorem branchPositions {id r bits m out} (h : branchScope id r bits m = .ok out) :
    out.slots = positions [] bits := by
  simp only [branchScope,buildScope,bindOK] at h
  obtain ⟨s,hs,h⟩ := h
  split at h
  · cases h; exact growPositions hs
  · contradiction

#print axioms branchPositions
end Yuta.Metatheory
