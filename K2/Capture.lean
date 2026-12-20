import K2.Budget

namespace Yuta.Mixed
open K1
variable {n : Nat}

def Repeatable (G : Env n) (v : Demand n) :=
  ∀ u, OK G u → ∀ q : D, OK G (fun i => u i + q * v i)

def Free (G : Env n) (v : Demand n) :=
  ∀ i c, (hi (G i)).get c = .many ∨ (v i).get c = 0

theorem room (a x : Q) (h : rank (a + x) ≤ rank a) :
    a = .many ∨ x = 0 := by
  cases a <;> cases x <;> first | decide | contradiction

theorem repeat_iff (G : Env n) (v : Demand n) : Repeatable G v ↔ Free G v := by
  constructor
  · intro rep i c
    have ok := rep (hi ∘ G) ⟨bounds G,fun _ _ => Nat.le_refl _⟩ 1
    have h := ok.2 i c
    simp only [Rig.om,Function.comp_apply] at h
    exact room _ _ h
  · intro free u hu q
    constructor
    · intro i c
      have inc (a b : Q) : rank a ≤ rank (a + b) := by cases a <;> cases b <;> decide
      exact Nat.le_trans (hu.1 i c) (inc _ ((q * v i).get c))
    · intro i c
      change rank ((u i).get c + (q.get c * (v i).get c)) ≤ rank ((hi (G i)).get c)
      rcases free i c with top|zero
      · rw [top]
        cases ((u i).get c + (q.get c * (v i).get c)) <;> decide
      · rw [zero,Rig.mc _ 0,Rig.zm,Rig.ac _ 0,Rig.za]
        exact hu.2 i c

theorem noCapture {G : Env n} {v : Demand n} (p : Repeatable G v)
    (i : Fin n) (lin : G i = .linear ∨ G i = .erased) : v i = 0 := by
  apply Grade.ext
  intro c
  refine ((repeat_iff _ _).mp p i c).resolve_left ?_
  rcases lin with h|h <;> rw [h] <;>
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> decide

-- Local duplicability. The original two-channel demand is never masked.
def Dup (G : Env n) (v : Demand n) :=
  ∀ i, (hi (G i)).get 0 = .many ∨ (v i).get 0 = 0

instance (G : Env n) (v : Demand n) : Decidable (Dup G v) := by unfold Dup; infer_instance

variable {G : Env n} {v : Demand n}

theorem Dup.zero (h : Dup G v) (i : Fin n) (lin : G i = .linear ∨ G i = .erased) :
    v i = 0 := by
  have z := (h i).resolve_left (by rcases lin with e|e <;> rw [e] <;> decide)
  apply Grade.ext
  intro c
  have ord := (v i).ordered 0 c (by omega)
  rw [z] at ord
  generalize (v i).get c = x at *
  cases x <;> first | rfl | contradiction

end Yuta.Mixed
