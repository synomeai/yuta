import Yuta.Kernel.Grades

/-! How a binder may be used, and the demands that fit it. No terms or
types are mentioned, so every kernel can share these definitions. -/
namespace YutaUsage

/-- Calls permitted on the function itself, independent of its parameter. -/
inductive Calls where
  | once | many
  deriving DecidableEq, Repr

/-- Modes for passing a value or evidence. -/
inductive PassMode where
  | linear | erased | reuse | ghostReuse
  deriving DecidableEq, Repr

/-- An index can be mentioned without consuming a value or evidence. -/
inductive Mode where
  | index
  /-- An index that is a type, or gives types, whose values may be copied. -/
  | copied
  | pass (mode : PassMode)
  deriving DecidableEq, Repr

def PassMode.many : PassMode → Bool
  | .reuse | .ghostReuse => true
  | _ => false

def unrestricted : Mode → Bool
  | .index | .copied => true
  | .pass b => PassMode.many b

def Mode.low : Mode → D
  | .pass .linear => 1
  | .pass .erased => pair 1 0 (by decide)
  | _ => 0

def Mode.weight : Mode → D
  | .index | .copied => 0
  | .pass .linear => 1
  | .pass .erased => pair 1 0 (by decide)
  | .pass .ghostReuse => pair .many 0 (by decide)
  | .pass .reuse => pair .many .many (by decide)

def Fits (b : Mode) (d : D) : Prop :=
  ∀ c, rank (b.low.get c) ≤ rank (d.get c) ∧ rank (d.get c) ≤ rank (b.weight.get c)

instance (b : Mode) (d : D) : Decidable (Fits b d) := by unfold Fits; infer_instance

def Mode.live : Mode → Bool
  | .pass .linear | .pass .reuse => true
  | _ => false

def Mode.consumes : Mode → Bool
  | .index | .copied => false
  | .pass _ => true

abbrev Demand (n : Nat) := Fin n → D

/-- Equal lower and upper bounds force exact usage in both channels. -/
theorem Fits.exact {b : Mode} {d : D} (h : Fits b d) (e : b.low = b.weight) :
    d = b.weight := by
  apply Grade.ext
  intro i
  have k := h i
  rw [e] at k
  exact rank_injective (Nat.le_antisymm k.2 k.1)

theorem Mode.consumes_iff (b : Mode) : b.consumes = true ↔ b.weight.get 0 ≠ 0 := by
  cases b with
  | index | copied => decide
  | pass b => cases b <;> decide

theorem bounds (b : Mode) (i : Fin 2) : rank (b.low.get i) ≤ rank (b.weight.get i) := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> cases b with
  | index | copied => decide
  | pass x => cases x <;> decide

end YutaUsage
