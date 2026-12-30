import Yuta.Surface.Partition
import Yuta.Surface.Incremental
import Yuta.Surface.Substitution
namespace OneContext

theorem Built.entry {D : Fams} {xs : List Item} (h : Built D xs)
    {n : Nat} {i} (atIndex : xs[n]? = some i) :
    ItemOK D (scope (xs.drop (n+1))) i := by
  induction h generalizing n with
  | nil => simp at atIndex
  | cons _ ok ih =>
    cases n with
    | zero => cases atIndex; exact ok
    | succ n => exact ih (by simpa using atIndex)

/-- Items are newest first. A block must justify every item over the
older part of that block followed by the original imported context. -/
def BlockOK (D : Fams) (base xs : List Item) : Prop :=
  ∀ n i, xs[n]? = some i → ItemOK D (scope (xs.drop (n+1) ++ base)) i

theorem Built.append_iff (D : Fams) (xs base : List Item) :
    Built D (xs ++ base) ↔ Built D base ∧ BlockOK D base xs := by
  induction xs with
  | nil => simp [BlockOK]
  | cons i xs ih =>
    constructor
    · intro h
      cases h with
      | cons tail ok =>
        obtain ⟨initial,block⟩ := ih.mp tail
        refine ⟨initial,?_⟩
        intro n j hit
        cases n with
        | zero => cases hit; exact ok
        | succ n => exact block n j (by simpa using hit)
    · rintro ⟨initial,block⟩
      exact .cons (ih.mpr ⟨initial,fun n j hit => block (n+1) j (by simpa using hit)⟩)
        (block 0 i rfl)

def BlocksOK (D : Fams) : List (List Item) → Prop
  | [] => True
  | xs :: rest => BlockOK D rest.flatten xs ∧ BlocksOK D rest

theorem Built.blocks_iff (D : Fams) (bs : List (List Item)) :
    Built D bs.flatten ↔ BlocksOK D bs := by
  induction bs with
  | nil => exact ⟨fun _ => trivial,fun _ => .nil⟩
  | cons xs rest ih => rw [List.flatten_cons,Built.append_iff,ih,BlocksOK,and_comm]

theorem Built.partition_iff (D : Fams) (xs : List Item) (p : Surface.Partition Item) :
    Built D xs ↔ BlocksOK D (p xs).val := by
  rw [← Built.blocks_iff,(p xs).property]

end OneContext

namespace Surface

/-- The executable kernel consumes declarations oldest first. -/
def Env.checkBlocks (base : Env) (bs : List (List Made)) : Option Env :=
  bs.foldlM Env.checkChunk base

theorem Env.checkBlocks_eq (base : Env) (bs : List (List Made)) :
    base.checkBlocks bs = base.checkChunk bs.flatten := by
  induction bs generalizing base with
  | nil => rfl
  | cons xs rest ih =>
    rw [List.flatten_cons,checkBlocks,List.foldlM_cons]
    cases h : base.checkChunk xs with
    | some next => rw [resume_eq h]; exact ih next
    | none =>
      unfold checkChunk at *
      rw [List.foldlM_append,h]
      rfl

theorem Env.partition_eq (base : Env) (xs : List Made) (p : Partition Made) :
    base.checkBlocks (p xs).val = base.checkChunk xs := by
  rw [checkBlocks_eq,(p xs).property]

end Surface
