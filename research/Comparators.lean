/-! What a chain of comparators does to an order between positions, forwards
and backwards. -/
namespace Comparators

/-! ## Weakest conditions before a suffix -/

-- Pullback along a deterministic, total suffix. The input remains
-- available in the goal, so a relation need not factor through a set.
def wp {X A B : Type} (f : A → B) (goal : X → B → Prop) :=
  fun x y => goal x (f y)

theorem weakest {X A B : Type} (f : A → B) (goal : X → B → Prop) (pre : X → A → Prop) :
    (∀ x y, pre x y → wp f goal x y) ↔
    (∀ x y z, pre x y → f y = z → goal x z) := by
  constructor
  · rintro h x y _ p rfl
    exact h x y p
  · exact fun h x y p => h x y _ p rfl

theorem composeWP {X A B C : Type} (f : A → B) (g : B → C) (goal : X → C → Prop) :
    wp (g ∘ f) goal = wp f (wp g goal) := rfl

-- Join the requested relation with the converse graph. Inverting the
-- graph of a deterministic function may yield many admissible witnesses.
theorem inverseGraph {X A B : Type} (f : A → B) (goal : X → B → Prop) (x : X) (y : A) :
    wp f goal x y ↔ ∃ z, goal x z ∧ f y = z := by
  constructor
  · exact fun h => ⟨_,h,rfl⟩
  · rintro ⟨_,h,rfl⟩
    exact h

theorem uniqueIntermediate {X A B : Type} (f : A → B) (h : Function.Injective f)
    (g : X → B) (x : X) {y z : A}
    (hy : wp f (fun a b => b = g a) x y)
    (hz : wp f (fun a b => b = g a) x z) : y = z := by
  exact h (Eq.trans hy (Eq.symm hz))

-- Pointwise witnesses do not imply a common implementation.
theorem noSharedChoice :
    (∀ x : Bool, ∃ flip : Bool, (if flip then !x else x) = false) ∧
    ¬ (∃ flip : Bool, ∀ x : Bool, (if flip then !x else x) = false) := by
  constructor
  · intro x; exact ⟨x,by cases x <;> rfl⟩
  · rintro ⟨f,h⟩
    cases f with
    | false => have := h true; contradiction
    | true => have := h false; contradiction

/-! ## Forwards: facts that a chain keeps -/

-- R i j means that slot i is known to be <= slot j.
abbrev Rel := Nat → Nat → Bool

def lower (r : Rel) (a b i j : Nat) : Bool :=
  if i == a then r a j || r b j else if i == b then r a j && r b j else r i j

def transfer (r : Rel) (a b i j : Nat) : Bool :=
  if i == j then true else if j == a then lower r a b i a && lower r a b i b
  else if j == b then lower r a b i a || lower r a b i b
  else lower r a b i j

def exchange (x : Nat → Nat) (a b i : Nat) :=
  if i == a then min (x a) (x b) else if i == b then max (x a) (x b) else x i

theorem transferSound {r : Rel} {x : Nat → Nat}
    (ok : ∀ i j, r i j = true → x i ≤ x j) (a b i j : Nat)
    (h : transfer r a b i j = true) : exchange x a b i ≤ exchange x a b j := by
  by_cases same : i = j
  · subst j; exact Nat.le_refl _
  have left : ∀ k, lower r a b i k = true → exchange x a b i ≤ x k := by
    intro k hk
    unfold lower at hk
    unfold exchange
    split at hk
    · rename_i eq
      rw [ite_eq_left eq]
      rcases Bool.or_eq_true_iff.mp hk with ha|hb
      · exact Nat.le_trans (Nat.min_le_left _ _) (ok _ _ ha)
      · exact Nat.le_trans (Nat.min_le_right _ _) (ok _ _ hb)
    · rename_i ne
      rw [ite_eq_right ne]
      split at hk
      · rename_i eq
        rw [ite_eq_left eq]
        obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hk
        exact Nat.max_le.mpr ⟨ok _ _ ha,ok _ _ hb⟩
      · rename_i ne'
        rw [ite_eq_right ne']
        exact ok _ _ hk
  rw [transfer,ite_eq_right (by simp [same])] at h
  change _ ≤ (if j == a then min (x a) (x b) else if j == b then max (x a) (x b) else x j)
  split at h
  · rename_i eq
    rw [ite_eq_left eq]
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact Nat.le_min.mpr ⟨left _ ha,left _ hb⟩
  · rename_i ne
    rw [ite_eq_right ne]
    split at h
    · rename_i eq
      rw [ite_eq_left eq]
      rcases Bool.or_eq_true_iff.mp h with ha|hb
      · exact Nat.le_trans (left _ ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (left _ hb) (Nat.le_max_right _ _)
    · rename_i ne'
      rw [ite_eq_right ne']
      exact left _ h

-- Check all branches of a component once, on constructor equations
-- with symbolic untouched slots, not on the product of all slot values.

abbrev Matrix := Array (Array Bool)

def matrix (n : Nat) (r : Rel) : Matrix :=
  Array.ofFn fun (i : Fin n) => Array.ofFn fun (j : Fin n) => r i.val j.val

def readFact (m : Matrix) : Rel :=
  fun i j => ((m[i]?.getD #[])[j]?).getD false

-- Materialize each intermediate matrix once before the next step.
def propagate (n : Nat) (m : Matrix) (p : Nat × Nat) :=
  matrix n (transfer (readFact m) p.1 p.2)

theorem propagateSound (n : Nat) (ps : List (Nat × Nat)) (m : Matrix) (x : Nat → Nat)
    (ok : ∀ i j, readFact m i j = true → x i ≤ x j) (i j : Nat)
    (cert : readFact (ps.foldl (propagate n) m) i j = true) :
    let y := ps.foldl (fun v p => exchange v p.1 p.2) x
    y i ≤ y j := by
  induction ps generalizing m x with
  | nil => exact ok i j cert
  | cons p ps ih =>
    refine ih (propagate n m p) (exchange x p.1 p.2) ?_ cert
    intro u v huv
    apply transferSound ok
    by_cases hu : u < n
    · by_cases hv : v < n
      · simpa [propagate,matrix,readFact,hu,hv] using huv
      · simp [propagate,matrix,readFact,hu,hv] at huv
    · simp [propagate,matrix,readFact,hu] at huv

/-! ## Backwards: the exact condition before a chain -/

-- An atom refers to the values at two positions before the suffix.
inductive Formula where
  | top
  | le (i j : Nat)
  | both (a b : Formula)
  | either (a b : Formula)
  deriving BEq, Inhabited

def Formula.eval (x : Nat → Nat) : Formula → Prop
  | .top => True
  | .le i j => x i ≤ x j
  | .both a b => a.eval x ∧ b.eval x
  | .either a b => a.eval x ∨ b.eval x

def atom (i j : Nat) := if i = j then Formula.top else Formula.le i j

def conj : Formula → Formula → Formula
  | .top,b => b
  | a,.top => a
  | a,b => .both a b

def disj : Formula → Formula → Formula
  | .top,_ | _,.top => .top
  | a,b => .either a b

@[simp] theorem atomEval (x : Nat → Nat) (i j : Nat) :
    (atom i j).eval x ↔ x i ≤ x j := by
  unfold atom
  split <;> simp_all [Formula.eval]

@[simp] theorem conjEval (x : Nat → Nat) (p q : Formula) :
    (conj p q).eval x ↔ p.eval x ∧ q.eval x := by
  cases p <;> cases q <;> simp [conj,Formula.eval]

@[simp] theorem disjEval (x : Nat → Nat) (p q : Formula) :
    (disj p q).eval x ↔ p.eval x ∨ q.eval x := by
  cases p <;> cases q <;> simp [disj,Formula.eval]

def beforeLeft (a b i j : Nat) : Formula :=
  if i == a then disj (atom a j) (atom b j)
  else if i == b then conj (atom a j) (atom b j)
  else atom i j

def beforePair (a b i j : Nat) : Formula :=
  if i == j then .top
  else if j == a then conj (beforeLeft a b i a) (beforeLeft a b i b)
  else if j == b then disj (beforeLeft a b i a) (beforeLeft a b i b)
  else beforeLeft a b i j

def pull (a b : Nat) : Formula → Formula
  | .top => .top
  | .le i j => beforePair a b i j
  | .both p q => conj (pull a b p) (pull a b q)
  | .either p q => disj (pull a b p) (pull a b q)

theorem leftEval (x : Nat → Nat) (a b i j : Nat) :
    (beforeLeft a b i j).eval x ↔ exchange x a b i ≤ x j := by
  unfold beforeLeft exchange
  repeat' split
  all_goals simp only [disjEval,conjEval,atomEval] <;> omega

theorem pairEval (x : Nat → Nat) (a b i j : Nat) :
    (beforePair a b i j).eval x ↔ exchange x a b i ≤ exchange x a b j := by
  by_cases h : i = j
  · subst j; simp [beforePair,Formula.eval]
  simp only [beforePair,beq_iff_eq,h,ite_false]
  conv => rhs; rhs; unfold exchange
  simp only [beq_iff_eq]
  repeat' split
  all_goals simp only [disjEval,conjEval,leftEval] <;> omega

theorem pullExact (x : Nat → Nat) (a b : Nat) (p : Formula) :
    (pull a b p).eval x ↔ p.eval (exchange x a b) := by
  induction p <;> simp [pull,Formula.eval,pairEval, *]

theorem suffixExact (x : Nat → Nat) (ops : List (Nat × Nat)) (p : Formula) :
    (ops.foldr (fun op goal => pull op.1 op.2 goal) p).eval x ↔
      p.eval (ops.foldl (fun v op => exchange v op.1 op.2) x) := by
  induction ops generalizing x with
  | nil => rfl
  | cons op ops ih => rw [List.foldr_cons,List.foldl_cons,pullExact,ih]

end Comparators
