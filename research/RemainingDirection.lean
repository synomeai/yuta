import research.Remaining

namespace Remaining.Direction

-- k is zero-based. Left input consumed means the hole is on the right.
def forward (k : Nat) (p : List Bool) : Nat ⊕ Bool :=
  if h : k < p.length then .inr p[k] else .inl (k-p.length)

def finish (s : Nat ⊕ Bool) (t : List Bool) : Option Bool :=
  match s with
  | .inl n => t[n]?
  | .inr b => some b

theorem forwardLaw (k : Nat) (p t : List Bool) :
    (p++t)[k]? = finish (forward k p) t := by
  unfold forward
  split
  · rename_i h
    rw [List.getElem?_append_left h,List.getElem?_eq_getElem h]; rfl
  · rename_i h
    rw [List.getElem?_append_right (Nat.le_of_not_lt h)]; rfl

theorem distinguish (x y : Nat ⊕ Bool)
    (h : ∀ t, finish x t = finish y t) : x = y := by
  cases x <;> cases y
  · rename_i a b
    have p := h (List.replicate (a+1) false)
    have q := h (List.replicate (b+1) false)
    simp [finish,List.getElem?_replicate] at p q
    congr 1; omega
  all_goals have := h []; simp [finish] at * <;> assumption

theorem forwardExact (k : Nat) (p q : List Bool) :
    forward k p = forward k q ↔ ∀ t : List Bool, (p++t)[k]? = (q++t)[k]? := by
  simp only [forwardLaw]
  exact ⟨fun e t => by rw [e],distinguish _ _⟩

-- Right input consumed means every one of the first k+1 elements
-- of the consumed suffix can still be selected by a left context.
theorem backwardExact (k : Nat) (p q : List Bool) :
    p.take (k+1) = q.take (k+1) ↔ ∀ t : List Bool, (t++p)[k]? = (t++q)[k]? := by
  constructor
  · intro eq t
    by_cases h : k < t.length
    · rw [List.getElem?_append_left h,List.getElem?_append_left h]
    · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
      have e := congrArg (fun l : List Bool => l[k-t.length]?) eq
      simpa [List.getElem?_take,show k-t.length < k+1 by omega] using e
  · intro eq
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take,List.getElem?_take]
    split
    · have h := eq (List.replicate (k-i) false)
      rw [List.getElem?_append_right (by simp),List.getElem?_append_right (by simp)] at h
      simpa [show k-(k-i) = i by omega] using h
    · rfl

-- Same public goal as B3.2f, now with an executable left-to-right update.
def next : Nat ⊕ Bool → Bool → Nat ⊕ Bool
  | .inl 0,b => .inr b
  | .inl (i+1),_ => .inl i
  | .inr x,_ => .inr x

theorem online (k : Nat) (p : List Bool) :
    p.foldl next (.inl k) = forward k p := by
  apply distinguish
  intro t
  rw [← forwardLaw]
  induction p generalizing k with
  | nil => rfl
  | cons b p ih =>
    cases k with
    | succ k => exact ih k
    | zero =>
      have fixed (q : List Bool) : q.foldl next (.inr b) = .inr b := by
        induction q with
        | nil => rfl
        | cons _ _ h => exact h
      change finish (p.foldl next (.inr b)) t = some b
      rw [fixed]; rfl

theorem sameAnswer (p : List Bool) :
    finish (p.foldl next (.inl 1)) [] = (FoundState.view (FoundState.scan p)).1 := by
  rw [online,← forwardLaw,FoundState.scanLaw,List.append_nil]

-- Re-encoding a completed summary of the same segment is directional.
-- This says nothing about changing which part of the input is still unread.
theorem forget (k : Nat) (p : List Bool) :
    forward k (p.take (k+1)) = forward k p := by
  unfold forward
  simp only [List.length_take]
  split <;> split <;> simp_all <;> omega

theorem noRestore :
    ¬ ∃ migrate : (Nat ⊕ Bool) → FoundState.Summary, ∀ p : List Bool, migrate (forward 1 p) = FoundState.scan p := by
  rintro ⟨m,h⟩
  have a : m (.inl 0) = FoundState.Summary.q1 := h [false]
  have b : m (.inl 0) = FoundState.Summary.q2 := h [true]
  rw [a] at b; contradiction

end Remaining.Direction
