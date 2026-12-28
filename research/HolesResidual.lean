import research.HolesDiscoverView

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
  · intro e q; simp only [e]
  · intro same
    obtain ⟨q,h⟩ := onto x
    exact h.symm.trans ((same q).mp h.symm).symm

theorem necessary {T : Type} {ask : A → B → Prop} {index : A → S}
    (minimal : Exact ask index) (enc : A → T) (out : T → B → Prop)
    (ok : ∀ x q, out (enc x) q ↔ ask x q) {x y} (h : enc x = enc y) :
    index x = index y := by
  apply (minimal x y).mpr
  intro q
  rw [← ok,← ok, h]

theorem thresholds (height : A → Nat) :
    Exact (fun x k => height x ≤ k) height := by
  intro x y
  constructor
  · intro e k; simp only [e]
  · intro h
    exact Nat.le_antisymm ((h _).mpr (Nat.le_refl _)) ((h _).mp (Nat.le_refl _))

-- With no access to the rest of the prefix, a summary must carry enough
-- information even if the producer may have already emitted some output.
structure Stream (A S : Type) where
  state : List A → S
  emitted : List A → List A
  finish : S → List A → List A

def Realizes (p : Stream A S) (spec : List A → List A) :=
  ∀ xs rest, p.emitted xs ++ p.finish (p.state xs) rest = spec (xs ++ rest)

theorem delayed (p : Stream Bool S) (h : Realizes p List.reverse) (xs : List Bool) :
    p.emitted xs = [] := by
  have a := h xs [true]
  have b := h xs [false]
  cases eq : p.emitted xs with
  | nil => rfl
  | cons x tail => simp [eq] at a b; grind

theorem reverseNeedsMemory (p : Stream Bool S) (h : Realizes p List.reverse) :
    Function.Injective p.state := by
  intro xs ys eq
  have a := h xs []
  have b := h ys []
  simp only [delayed p h, List.nil_append,List.append_nil,eq] at a b
  simpa using congrArg List.reverse (a.symm.trans b)

def immediate : Stream A Unit := ⟨fun _ => (), id, fun _ rest => rest⟩
theorem immediateCopy : Realizes (immediate (A := A)) id := fun _ _ => rfl

def buffer : Stream A (List A) :=
  ⟨List.reverse,fun _ => [],fun acc rest => rest.reverse ++ acc⟩
theorem bufferReverse : Realizes (buffer (A := A)) List.reverse := by
  intro xs rest; simp [buffer]

-- Decide what kind of repair a failed fold equation calls for.
-- If two equal child results require different parents, no library
-- extension with this signature can solve the problem.
theorem helperExists (g : List A → B) :
    (∃ op : A → B → B, ∀ x xs, op x (g xs) = g (x::xs)) ↔
      ∀ x xs ys, g xs = g ys → g (x::xs) = g (x::ys) := by
  letI : Nonempty B := ⟨g []⟩
  constructor
  · rintro ⟨op,h⟩ x xs ys eq
    rw [← h,← h,eq]
  · intro law
    have choice (x : A) : ∃ op : B → B, ∀ xs, op (g xs) = g (x::xs) :=
      (DiscoverView.factors g (fun xs => g (x::xs))).mpr (law x)
    exact ⟨fun x => (choice x).choose,fun x => (choice x).choose_spec⟩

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

theorem correct (f : List A → A → List A) (law : Extends f) (xs : List A) :
    client f xs = xs.reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [client,ih,law xs x]

-- The observable result may forget ownership. Here distinct source
-- positions are retained until the payload projection.
theorem transfer {f : List A → A → List A} (law : Extends f)
    (xs : List A) : (client f xs).Perm xs := by
  rw [correct f law]
  exact List.reverse_perm _

theorem eraseCommutes {f : List A → A → List A} {g : List B → B → List B}
    (hf : Extends f) (hg : Extends g) (erase : A → B) (xs : List A) :
    (client f xs).map erase = client g (xs.map erase) := by
  simp [correct f hf,correct g hg]

-- Two live tickets with equal payloads differ by their owner label.
-- Returning them unchanged fools a value-only check of reversal.
theorem valueOnly :
    ∃ xs : List (Nat × Bool), xs.map Prod.snd = xs.reverse.map Prod.snd ∧ xs ≠ xs.reverse :=
  ⟨[(0,false),(1,false)],rfl,by decide⟩

-- Two independent budgets cannot be represented by one counter updated
-- by fixed nonnegative increments, even with an arbitrary decoder.
theorem noScalar (a b : Nat) :
    ¬ Exact (fun (xs : List Bool) (q : Bool × Nat) => xs.count q.1 ≤ q.2)
      (fun xs => a * xs.count false + b * xs.count true) := by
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
