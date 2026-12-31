import research.Memory.Acceptance

namespace Yuta.Memory.Transfer
open Model

/-- Distinct parents contribute distinct edges, even for identical boxes. -/
theorem twoParents {h : Heap} {i j : Nat} {b c : Box} {v : Value}
    (left : cell h i = some b) (right : cell h j = some c)
    (x : v ∈ vals b.fields) (y : v ∈ vals c.fields)
    (ne : i ≠ j) : 2 ≤ (edges h).count v := by
  have still : cell (h.set i none) j = some c := by rw [setOther ne, right]
  have pos := List.count_pos_iff.mpr (fieldEdge still y)
  have first := List.count_pos_iff.mpr x
  have eq := updateEdges (getCell left) none v
  change (edges (h.set i none)).count v + (vals b.fields).count v =
    (edges h).count v + 0 at eq
  omega

/-- The part of a passed argument reachable from other roots must be shareable.
    No assumption on allocation order or disjointness of subtrees is needed. -/
theorem separate {h : Heap} {share : Nat → Prop} {i : Nat} {r : List Value}
    (unique : ∀ j b, cell h j = some b → ¬ share j → incoming h (.ptr i :: r) j = 1)
    (children : Children share h)
    (live : ∀ j, Reach h [.ptr i] j → ∃ b, cell h j = some b) :
    ∀ j, Reach h [.ptr i] j → Reach h r j → share j := by
  intro j l
  induction l with
  | @root j mem =>
    have eq : j = i := by simpa using mem
    subst j
    intro other
    apply Classical.byContradiction; intro no
    obtain ⟨b,e⟩ := live i (.root mem)
    have one := unique i b e no
    simp only [incoming,List.count_cons_self] at one
    cases other with
    | root hit =>
      have := List.count_pos_iff.mpr hit
      omega
    | field _ get hit =>
      have := List.count_pos_iff.mpr (fieldEdge get hit)
      omega
  | @field j k b path get hit ih =>
    intro other
    apply Classical.byContradiction; intro no
    obtain ⟨c,e⟩ := live j (.field path get hit)
    have one := unique j c e no
    unfold incoming at one
    cases other with
    | root inRest =>
      have mem : Value.ptr j ∈ (Value.ptr i :: r) := .tail _ inRest
      have := List.count_pos_iff.mpr mem
      have := List.count_pos_iff.mpr (fieldEdge get hit)
      omega
    | @field _ k' b' path' get' hit' =>
      by_cases eq : k = k'
      · subst k'
        exact no (children k b get (ih path') j hit)
      · have := twoParents get get' hit hit' eq
        omega

#print axioms separate
end Yuta.Memory.Transfer
