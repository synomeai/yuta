import K98
namespace Yuta.K98.Batch
open K7 Mixed K1

variable {n : Nat}

-- Count logical uses at the saturated grade (many contributes 2).
def weight (is : List (Fin n)) (d : Demand n) :=
  (is.map fun i => rank ((d i).get 0)).sum

theorem weightBound (is : List (Fin n)) {a b d : Demand n}
    (h : Below d (fun i => a i + b i)) :
    weight is d ≤ weight is a + weight is b := by
  induction is with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    have e := h i 0
    have s (x y : Q) : rank (x+y) ≤ rank x + rank y := by
      cases x <;> cases y <;> decide
    have t := Nat.le_trans e (s ((a i).get 0) ((b i).get 0))
    simp only [weight,List.map_cons,List.sum_cons] at ih ⊢
    omega

def mass (d : Demand n) := weight (List.finRange n) d
def bound (xs : List Nat) := xs.foldr max 0

theorem memberBound {k : Nat} {xs : List Nat} (h : k ∈ xs) : k ≤ bound xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    change k ≤ max x (bound xs)
    rcases List.mem_cons.mp h with rfl|e
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih e) (Nat.le_max_right ..)

end Yuta.K98.Batch
