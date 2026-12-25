namespace B64C

-- Flat unary Count expressions after substitution of the induction hypothesis.
-- false d means d, true d means k + d, where the child capacity is k+1.
structure Form where
  variablePart : Bool
  offset : Nat
  deriving DecidableEq, Repr

def Form.atK (x : Form) (k : Nat) := if x.variablePart then k + x.offset else x.offset

theorem twoPoints (x y : Form) :
    (∀ k, x.atK k = y.atK k) ↔ x.atK 0 = y.atK 0 ∧ x.atK 1 = y.atK 1 := by
  constructor
  · exact fun h => ⟨h 0,h 1⟩
  · rcases x with ⟨_|_,a⟩ <;> rcases y with ⟨_|_,b⟩ <;>
      simp [Form.atK] <;> omega

def zero : Form := ⟨false,0⟩

-- k encodes capacity k+1. Only behavior on states satisfying the IH matters.
abbrev Reading := Fin 4 → Nat
def goal (k : Nat) : Reading := fun i => [0,k,0,k+1][i.val]'i.isLt
def next : Fin 4 → Form := fun i => [zero,⟨true,1⟩,zero,⟨true,2⟩][i.val]'i.isLt

theorem nextAt (k : Nat) (i : Fin 4) : (next i).atK k = goal (k+1) i := by
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl

theorem threeCapacities (read : Nat → Reading) (step : Fin 4 → Form)
    (law : ∀ k, read k = goal k → ∀ i, read (k+1) i = (step i).atK k) :
    (∀ k, read k = goal k) ↔ read 0 = goal 0 ∧ read 1 = goal 1 ∧ read 2 = goal 2 := by
  constructor
  · exact fun h => ⟨h 0,h 1,h 2⟩
  rintro ⟨a,b,c⟩
  have eq (i : Fin 4) : ∀ k, (step i).atK k = (next i).atK k := by
    apply (twoPoints _ _).mpr
    exact ⟨(law 0 a i).symm.trans ((congrFun b i).trans (nextAt 0 i).symm),
           (law 1 b i).symm.trans ((congrFun c i).trans (nextAt 1 i).symm)⟩
  intro k
  induction k with
  | zero => exact a
  | succ k ih => exact funext fun i => (law k ih i).trans ((eq i k).trans (nextAt k i))

end B64C
