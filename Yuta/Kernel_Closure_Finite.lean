import Yuta.Kernel_Closure_Layer
namespace Yuta.Closure
open scoped Yuta.Minimality.Facts

/-- Height of a derivation tree, never an evaluation parameter. -/
def stage : Nat → Family
  | 0 => fun _ => False
  | n+1 => Layer (stage n)

theorem growsTo {i j : Nat} (h : i ≤ j) : stage i ≤ stage j := by
  induction i generalizing j with
  | zero => exact fun _ p => False.elim p
  | succ i ih =>
    cases j with
    | zero => cases h
    | succ j => exact positive (ih (Nat.le_of_succ_le_succ h))

theorem founded {x} : Holds x ↔ ∃ n, stage n x := by
  constructor
  · intro h
    refine h (fun y => ∃ n, stage n y) ?_
    intro y proof
    obtain ⟨n,k⟩ := laterLayer (Q := stage)
      (fun _ ⟨i,p⟩ => ⟨i,fun _ e => growsTo e _ p⟩) proof
    exact ⟨n+1,k n (Nat.le_refl n)⟩
  · rintro ⟨n,p⟩
    induction n generalizing x with
    | zero => exact False.elim p
    | succ n ih => exact build (positive @ih x p)

end Yuta.Closure
