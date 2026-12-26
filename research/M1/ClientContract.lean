import research.M1.RequirementComposition

namespace M1.Total
open UK2 UK3 YutaUsage

-- The three probes are demands, not modes.
def probes (m : Option Mode) :=
  (decide (FitsRest m 0), decide (FitsRest m 1), decide (FitsRest m (pair 1 0 (by decide))))

private theorem choices (m : Option Mode) :
    m = none ∨ m = some .index ∨ m = some lin ∨ m = some (.pass .erased) ∨
    m = some (.pass .reuse) ∨ m = some (.pass .ghostReuse) := by
  cases m with
  | none => decide
  | some m => cases m with
    | index | copied => decide
    | pass p => cases p <;> decide

theorem distinguish (m n : Option Mode) (h : probes m = probes n) : m = n := by
  rcases choices m with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases choices n with rfl|rfl|rfl|rfl|rfl|rfl <;> revert h <;> decide

theorem byClients (m n : Option Mode) :
    m = n ↔ ∀ y, FitsRest m y ↔ FitsRest n y := by
  constructor
  · rintro rfl _; rfl
  · intro e; apply distinguish; simp only [probes,e]

theorem contract_exact (m n : Mode) (x y : D) :
    remaining m x = remaining n y ↔ ∀ z, Fits m (x + z) ↔ Fits n (y + z) := by
  simp only [byClients,remaining_iff]

theorem minimalInfo {S : Type} (q : Mode → D → S)
    (safe : ∀ m n x y, q m x = q n y → ∀ z, Fits m (x + z) ↔ Fits n (y + z))
    (m n x y) (e : q m x = q n y) : remaining m x = remaining n y :=
  (contract_exact ..).mpr (safe m n x y e)

theorem advance_eq (m : Mode) (x y : D) :
    advance (remaining m x) y = remaining m (x+y) :=
  (byClients ..).mpr (staged m x y)

#print axioms minimalInfo
#print axioms advance_eq
end M1.Total
