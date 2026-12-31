import research.RequirementComposition
import research.AdmissionPreservation

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory YutaUsage

-- The three probes are demands, not modes.
def probes (m : Option Mode) :=
  (decide (FitsRest m 0), decide (FitsRest m 1), decide (FitsRest m (pair 1 0 (by decide))))

/-- Two indices are counted alike, and what remains is the plain one. -/
theorem remainingPlain (m : Mode) (x : D) : remaining m x ≠ some .copied := by
  unfold remaining
  cases m with
  | index | copied => split <;> (try split) <;> simp
  | pass p => cases p <;> (split <;> (try split) <;> simp)

private theorem choices (m : Option Mode) (plain : m ≠ some .copied) :
    m = none ∨ m = some .index ∨ m = some lin ∨ m = some (.pass .erased) ∨
    m = some (.pass .reuse) ∨ m = some (.pass .ghostReuse) := by
  cases m with
  | none => decide
  | some m => cases m with
    | index => decide
    | copied => exact absurd rfl plain
    | pass p => cases p <;> decide

theorem distinguish (m n : Option Mode) (hm : m ≠ some .copied) (hn : n ≠ some .copied) (h : probes m = probes n) : m = n := by
  rcases choices m hm with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases choices n hn with rfl|rfl|rfl|rfl|rfl|rfl <;> revert h <;> decide

theorem byClients (m n : Option Mode) (hm : m ≠ some .copied) (hn : n ≠ some .copied) :
    m = n ↔ ∀ y, FitsRest m y ↔ FitsRest n y := by
  constructor
  · rintro rfl _; rfl
  · intro e; apply distinguish _ _ hm hn; simp only [probes,e]

theorem contract_exact (m n : Mode) (x y : D) :
    remaining m x = remaining n y ↔ ∀ z, Fits m (x + z) ↔ Fits n (y + z) := by
  rw [byClients _ _ (remainingPlain _ _) (remainingPlain _ _)]
  simp only [remaining_iff]

theorem minimalInfo {S : Type} (q : Mode → D → S)
    (safe : ∀ m n x y, q m x = q n y → ∀ z, Fits m (x + z) ↔ Fits n (y + z))
    (m n x y) (e : q m x = q n y) : remaining m x = remaining n y :=
  (contract_exact ..).mpr (safe m n x y e)

theorem advance_eq (m : Mode) (x y : D) :
    advance (remaining m x) y = remaining m (x+y) :=
  (byClients _ _ (by unfold advance; cases remaining m x <;> simp [remainingPlain]) (remainingPlain _ _)).mpr (staged m x y)

#print axioms minimalInfo
#print axioms advance_eq
end Yuta.Decision.Total
