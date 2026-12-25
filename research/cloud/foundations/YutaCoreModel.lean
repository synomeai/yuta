import Init

/- Independent design experiment. A finite program over a flat partial heap.
   No allocation, pointer arithmetic, aliasing of distinct addresses, or concurrency.
   This file proves properties of the model, not of the yuta compiler. -/
namespace YutaCoreModel

abbrev Heap := Nat → Option Nat
abbrev Assertion := Heap → Prop

-- A part is exact: a cell owns only its own address.
def Cell (p a : Nat) (h : Heap) : Prop :=
  h p = some a ∧ ∀ z, z ≠ p → h z = none

-- At each address, at most one side contributes a value.
def Join (l r h : Heap) : Prop :=
  ∀ z, (l z = none ∧ h z = r z) ∨ (r z = none ∧ h z = l z)

def Sep (A B : Assertion) (h : Heap) : Prop :=
  ∃ l r, Join l r h ∧ A l ∧ B r

theorem sepComm (A B : Assertion) (h : Heap) :
    Sep A B h → Sep B A h := by
  rintro ⟨l, r, j, al, br⟩
  exact ⟨r, l, fun z => (j z).symm, br, al⟩

theorem exclusive (p q a b : Nat) (h : Heap)
    (s : Sep (Cell p a) (Cell q b) h) : p ≠ q := by
  rintro rfl
  obtain ⟨l, r, j, hl, hr⟩ := s
  rcases j p with k | k
  · cases hl.1.symm.trans k.1
  · cases hr.1.symm.trans k.1

def put (h : Heap) (p v : Nat) : Heap :=
  fun z => if z = p then some v else h z

-- Prove locality of a single update, rather than postulating a frame rule.
theorem writeFrame {p a : Nat} {h : Heap} {R : Assertion}
    (pre : Sep (Cell p a) R h) (v : Nat) :
    h p = some a ∧ Sep (Cell p v) R (put h p v) := by
  obtain ⟨l, r, j, cl, rr⟩ := pre
  have atp : r p = none ∧ h p = l p := by
    rcases j p with k | k
    · cases cl.1.symm.trans k.1
    · exact k
  refine ⟨atp.2.trans cl.1, put l p v, r, ?_, ?_, rr⟩
  · intro z
    by_cases e : z = p
    · subst z
      exact Or.inr ⟨atp.1, by simp [put]⟩
    · simpa [put, e] using j z
  · exact ⟨by simp [put], fun z e => by simp [put, e, cl.2 z e]⟩

-- Missing cells cause failure. The fallback of a failed read is never executed.
def swap (p q : Nat) (h : Heap) : Option Heap := do
  let x ← h p
  let y ← h q
  return put (put h p y) q x

theorem swapCorrect (p q a b : Nat) (h : Heap)
    (pre : Sep (Cell p a) (Cell q b) h) :
    ∃ out, swap p q h = some out ∧ Sep (Cell p b) (Cell q a) out := by
  have hp := writeFrame pre b
  have hq := writeFrame (sepComm _ _ _ pre) a
  have last := writeFrame (sepComm _ _ _ hp.2) a
  refine ⟨put (put h p b) q a, ?_, sepComm _ _ _ last.2⟩
  simp [swap, hp.1, hq.1]

-- An alternative statement for a larger heap, including all untouched cells.
theorem swapPreservesOthers (h : Heap) (p q a b : Nat) (ne : p ≠ q)
    (hp : h p = some a) (hq : h q = some b) :
    ∃ out, swap p q h = some out ∧ out p = some b ∧ out q = some a ∧
      ∀ z, z ≠ p → z ≠ q → out z = h z := by
  refine ⟨put (put h p b) q a, ?_, ?_, ?_, ?_⟩
  · simp [swap, hp, hq]
  · simp [put, ne]
  · simp [put]
  · intro z zp zq
    simp [put, zp, zq]

-- Non-vacuity: a real input heap satisfies the separation precondition.
def one (p a : Nat) : Heap := put (fun _ => none) p a

theorem inhabited (p q a b : Nat) (ne : p ≠ q) :
    Sep (Cell p a) (Cell q b) (put (one p a) q b) := by
  refine ⟨one p a, one q b, ?_, ?_, ?_⟩
  · intro z
    by_cases e : z = q
    · subst z
      exact Or.inl ⟨by simp [one, put, Ne.symm ne], by simp [one, put]⟩
    · exact Or.inr ⟨by simp [one, put, e], by simp [put, e]⟩
  · exact ⟨by simp [one, put], fun z e => by simp [one, put, e]⟩
  · exact ⟨by simp [one, put], fun z e => by simp [one, put, e]⟩

def wrong (p q : Nat) (h : Heap) : Option Heap := do
  let _ ← h p
  let y ← h q
  return put (put h p y) q y

theorem wrongCounterexample :
    ∃ h out, Sep (Cell 0 7) (Cell 1 9) h ∧ wrong 0 1 h = some out ∧
      out 1 ≠ some 7 := by
  exact ⟨_, put (put (put (one 0 7) 1 9) 0 9) 1 9,
    inhabited 0 1 7 9 (by decide), rfl, by decide⟩

#print axioms sepComm
#print axioms exclusive
#print axioms writeFrame
#print axioms swapCorrect
#print axioms swapPreservesOthers
#print axioms inhabited
#print axioms wrongCounterexample
end YutaCoreModel
