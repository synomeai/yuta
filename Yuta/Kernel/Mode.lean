import Yuta.Kernel.Grades

/-! How a binder may be used, and the demands that fit it. No terms or
types are mentioned, so every kernel can share these definitions. -/
namespace YutaUsage

/-- Calls permitted on the function itself, independent of its parameter. -/
inductive Calls where
  | once | many
  deriving DecidableEq, Repr

/-- A compact ordered grade and the independent type-index copy fact.
The two invariants are proofs, erased by the compiler. -/
structure Grant where
  logical : Q
  runtime : Q
  marked : Bool
  ordered : rank runtime ≤ rank logical
  indexOnly : marked = true → logical = 0
  deriving DecidableEq, Repr

namespace Grant

def index : Grant := ⟨0,0,false,by decide,by decide⟩
def copied : Grant := ⟨0,0,true,by decide,by decide⟩
def linear : Grant := ⟨1,1,false,by decide,by decide⟩
def erased : Grant := ⟨1,0,false,by decide,by decide⟩
def reuse : Grant := ⟨.many,.many,false,by decide,by decide⟩
def ghostReuse : Grant := ⟨.many,0,false,by decide,by decide⟩
def mixed : Grant := ⟨.many,1,false,by decide,by decide⟩

theorem cases (b : Grant) : b = index ∨ b = copied ∨ b = linear ∨ b = erased ∨
    b = reuse ∨ b = ghostReuse ∨ b = mixed := by
  obtain ⟨l,r,m,h,i⟩ := b
  cases l <;> cases r <;> cases m <;>
    first | contradiction | simp_all [index,copied,linear,erased,reuse,ghostReuse,mixed] <;> decide

/-- Use closed grades so lookup does not construct a new function. -/
def weight (b : Grant) : D :=
  match b.logical, b.runtime with
  | .none, _ => 0
  | .once, .none => pair 1 0 (by decide)
  | .once, _ => 1
  | .many, .none => pair .many 0 (by decide)
  | .many, .once => pair .many 1 (by decide)
  | .many, .many => pair .many .many (by decide)

theorem logical_eq (b : Grant) : b.weight.get 0 = b.logical := by
  rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem runtime_eq (b : Grant) : b.weight.get 1 = b.runtime := by
  rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- A live transfer forces a logical transfer, even at (ω,1). -/
def low (b : Grant) : D :=
  if b.runtime == 1 then 1 else if b.logical == 1 then pair 1 0 (by decide) else 0

def live (b : Grant) : Bool := b.runtime != 0
def consumes (b : Grant) : Bool := b.logical != 0

theorem consumes_iff (b : Grant) : b.consumes = true ↔ b.weight.get 0 ≠ 0 := by
  simp [consumes,logical_eq]

theorem marked_iff (b : Grant) : b.marked = true ↔ b = copied := by
  rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end Grant

def unrestricted (b : Grant) : Bool := b.logical != 1 && b.runtime != 1

def Fits (b : Grant) (d : D) : Prop :=
  ∀ c, rank (b.low.get c) ≤ rank (d.get c) ∧ rank (d.get c) ≤ rank (b.weight.get c)

instance (b : Grant) (d : D) : Decidable (Fits b d) := by unfold Fits; infer_instance

abbrev Demand (n : Nat) := Fin n → D

/-- Equal lower and upper bounds force exact usage in both channels. -/
theorem Fits.exact {b : Grant} {d : D} (h : Fits b d) (e : b.low = b.weight) :
    d = b.weight := by
  apply Grade.ext
  intro i
  have k := h i
  rw [e] at k
  exact rank_injective (Nat.le_antisymm k.2 k.1)

theorem bounds (b : Grant) (i : Fin 2) : rank (b.low.get i) ≤ rank (b.weight.get i) := by
  rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> match i with
  | 0 | 1 => decide

end YutaUsage
