import Std

/-! One fixed-layout slot per address. The returned value and every surviving
read are observable. The physical identity of the result is not. -/
namespace Storage
variable {α : Type}
abbrev Store (α : Type) := Nat → α

def write (h : Store α) (p : Nat) (v : α) : Store α :=
  fun q => if q = p then v else h q

def observe (live : List Nat) (v : α) (h : Store α) := (v, live.map h)

/-- Allocating the result outside the old heap leaves old reads intact. -/
def fresh (h : Store α) (live : List Nat) (v : α) := observe live v h

def reuse (h : Store α) (live : List Nat) (p : Nat) (v : α) :=
  let h' := write h p v
  observe live (h' p) h'

theorem criterion (h : Store α) (live : List Nat) (p : Nat) (v : α) :
    reuse h live p v = fresh h live v ↔ p ∉ live ∨ v = h p := by
  simp only [reuse,fresh,observe,Prod.mk.injEq,write,ite_true,true_and,List.map_inj_left]
  constructor
  · intro same
    by_cases hp : p ∈ live
    · exact Or.inr (by simpa using same p hp)
    · exact Or.inl hp
  · intro allowed q hq
    split
    · subst q; exact allowed.resolve_left (fun nh => nh hq)
    · rfl

def choose (h : Store α) (live : List Nat) (p : Nat) (v : α) :=
  if p ∈ live then fresh h live v else reuse h live p v

theorem choose_safe (h : Store α) (live : List Nat) (p : Nat) (v : α) :
    choose h live p v = fresh h live v := by
  unfold choose
  split
  · rfl
  · exact (criterion ..).mpr (.inl ‹_›)

-- Two surviving reads can refer to the very same cell, even if the source
-- variable passed to the operation was consumed exactly once.
example : reuse (fun _ => false) [3,3] 3 true ≠ fresh (fun _ => false) [3,3] true := by decide
#print axioms criterion
end Storage
