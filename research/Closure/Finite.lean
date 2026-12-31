import research.Closure.Layer
namespace Yuta.Closure
open scoped Yuta.Minimality.Facts

/-- Height of a derivation tree, never an evaluation parameter. -/
def stage : Nat → Family
  | 0 => fun _ => False
  | n+1 => Layer (stage n)

theorem grows (n : Nat) : stage n ≤ stage (n+1) := by
  induction n with
  | zero => exact fun _ p => False.elim p
  | succ n ih => exact positive ih

theorem growsTo {i j : Nat} (h : i ≤ j) : stage i ≤ stage j := by
  induction h with
  | refl => exact fun _ e => e
  | step _ ih => exact fun f e => grows _ f (ih f e)

def Finite : Family := fun x => ∃ n, stage n x

theorem bounded : Finite ≤ Holds := by
  rintro x ⟨n,p⟩
  induction n generalizing x with
  | zero => exact False.elim p
  | succ n ih => exact build (positive (fun _ => ih _) x p)

theorem finiteClosed : Closed Layer Finite := by
  intro x proof
  have later (y) : Finite y → Eventually stage (fun p => p y) := by
    rintro ⟨n,q⟩
    exact ⟨n,fun _ e => growsTo e _ q⟩
  obtain ⟨n,h⟩ := laterLayer later proof
  exact ⟨n+1,h n (Nat.le_refl n)⟩

theorem founded {x} : Holds x ↔ ∃ n, stage n x :=
  ⟨fun h => h _ finiteClosed,bounded x⟩

end Yuta.Closure
