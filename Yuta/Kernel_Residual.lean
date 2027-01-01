import Yuta.Kernel_Information

/-! B3.2f. Representation lower bounds depend on an observation boundary.
The encoder is allowed any implementation, not just the synthesis grammar. -/
namespace Residual
variable {A B S : Type}

-- An exact index for a family of questions. The probe exposing the
-- difference need not be bounded independently of the inputs.
def Exact (ask : A → B → Prop) (index : A → S) :=
  ∀ x y, index x = index y ↔ ∀ q, ask x q ↔ ask y q

theorem kernel (key : A → B) (query : S → B)
    (onto : ∀ x, ∃ q, query q = key x) :
    Exact (fun x q => key x = query q) key := by
  intro x y
  constructor
  · intro e q; exact ⟨e.symm.trans, e.trans⟩
  · intro same
    obtain ⟨q,h⟩ := onto x
    exact h.symm.trans ((same q).mp h.symm).symm

/-- An exact index captures precisely the distinctions needed to answer
each query, even when an encoder leaves some messages unreachable. -/
theorem Exact.answers_iff {T : Type} {ask : A → B → Prop} {index : A → S}
    (exactIndex : Exact ask index) (enc : A → T) :
    (∀ q, ∃ test : T → Prop, ∀ x, test (enc x) ↔ ask x q) ↔
      Yuta.Information.Keeps enc index :=
  (Yuta.Information.factorFamily enc (fun q x => ask x q)).trans
    ⟨fun h x y e => (exactIndex x y).mpr (h x y e),
     fun h x y e => (exactIndex x y).mp (h x y e)⟩

theorem thresholds (height : A → Nat) :
    Exact (fun x k => height x ≤ k) height := by
  intro x y
  constructor
  · intro e k; simp only [e]
  · intro h
    exact Nat.le_antisymm ((h _).mpr (Nat.le_refl _)) ((h _).mp (Nat.le_refl _))

/-- A counter answering a family of threshold questions is already exact:
two different values can be separated by a threshold. -/
theorem exactOfThresholds {ask : A → Nat → Prop} {height : A → Nat}
    (spec : ∀ x k, height x ≤ k ↔ ask x k) : Exact ask height := by
  intro x y
  exact (thresholds height x y).trans
    ⟨fun h k => (spec x k).symm.trans ((h k).trans (spec y k)),
     fun h k => (spec x k).trans ((h k).trans (spec y k).symm)⟩

-- Decide what kind of repair a failed fold equation calls for.
-- If two equal child results require different parents, no library
-- extension with this signature can solve the problem.
theorem helperExists (g : List A → B) :
    (∃ op : A → B → B, ∀ x xs, op x (g xs) = g (x::xs)) ↔
      ∀ x xs ys, g xs = g ys → g (x::xs) = g (x::ys) := by
  letI : Nonempty B := ⟨g []⟩
  exact Yuta.Information.indexed_iff (fun _ : A => g) (fun x xs => g (x::xs))

-- If every result can occur, two helpers satisfying the same parent
-- equation must agree even outside the observed sample.
theorem uniqueHelper (g : List A → B) (onto : Function.Surjective g)
    (f h : A → B → B) (hf : ∀ x xs, f x (g xs) = g (x::xs))
    (hh : ∀ x xs, h x (g xs) = g (x::xs)) : f = h := by
  funext x b
  obtain ⟨xs,rfl⟩ := onto b
  rw [hf,hh]

-- Under an immediate, single-use constructor-only right fold the only
-- way to use a fresh element and an opaque list is to prepend.
theorem noConsReverse :
    ¬ ∀ (x : Bool) (xs : List Bool), x :: xs.reverse = (x::xs).reverse := by
  intro h; have := h false [true]; contradiction

-- What the parent actually demands of the missing operation. Reverse
-- is onto, so this characterizes the helper even on arbitrary tails.
def Extends (f : List A → A → List A) :=
  ∀ xs x, f xs.reverse x = (x::xs).reverse

theorem helperIff (f : List A → A → List A) :
    Extends f ↔ ∀ ys x, f ys x = ys ++ [x] := by
  constructor
  · intro h ys x; simpa using h ys.reverse x
  · intro h xs x; simp [h]

-- A client theorem depending only on the extension law. No identity or
-- proof about a particular provider is used.
def client (f : List A → A → List A) : List A → List A
  | [] => []
  | x::xs => f (client f xs) x

theorem client_reverse (f : List A → A → List A) (law : Extends f) (xs : List A) :
    client f xs = xs.reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [client,ih,law xs x]

-- The observable result may forget ownership. Here distinct source
-- positions are retained until the payload projection.
theorem transfer {f : List A → A → List A} (law : Extends f)
    (xs : List A) : (client f xs).Perm xs := by
  rw [client_reverse f law]
  exact List.reverse_perm _

theorem eraseCommutes {f : List A → A → List A} {g : List B → B → List B}
    (hf : Extends f) (hg : Extends g) (erase : A → B) (xs : List A) :
    (client f xs).map erase = client g (xs.map erase) := by
  simp [client_reverse f hf,client_reverse g hg]

-- Two live tickets with equal payloads differ by their owner label.
-- Returning them unchanged fools a value-only check of reversal.
theorem valueOnly :
    ∃ xs : List (Nat × Bool), xs.map Prod.snd = xs.reverse.map Prod.snd ∧ xs ≠ xs.reverse :=
  ⟨[(0,false),(1,false)],rfl,by decide⟩

/-- The question chooses which counter to inspect as well as its limit. -/
def withinBudget (xs : List Bool) (q : Bool × Nat) := xs.count q.1 ≤ q.2

-- Two independent budgets cannot be represented by one counter updated
-- by fixed nonnegative increments, even with an arbitrary decoder.
theorem noScalar (a b : Nat) :
    ¬ Exact withinBudget
      (fun xs => a * xs.count false + b * xs.count true) := by
  unfold withinBudget
  intro h
  by_cases e : a = 0
  · have bad := (h [false] []).mp (by simp [e]) (false,0)
    simp at bad
  · have same := (h (List.replicate b false) (List.replicate a true)).mp
      (by simp [List.count_replicate, Nat.mul_comm]) (true,0)
    simp [List.count_replicate,e] at same

-- The test suite cannot bound an unknown specification. This impostor
-- first becomes observably different just past any chosen sample horizon.
theorem late (n : Nat) :
    ∃ f : Nat → Nat, (∀ i ≤ n, f i = i) ∧ ¬ (∀ i, f i = i) := by
  refine ⟨fun i => if i ≤ n then i else i+1,fun i h => ite_eq_left h,?_⟩
  intro h
  simpa using h (n+1)

end Residual
