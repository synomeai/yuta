import Init

/-! A summary may hide choices within the component. Which guarantees
    can be recovered for *every* provider with the same summary? -/
namespace CompositionBoundary
variable {I K C : Type}

def safe (view : I → K) (accept : C → I → Prop) (c : C) (k : K) : Prop :=
  ∀ i, view i = k → accept c i

theorem largestSound (view : I → K) (accept : C → I → Prop) (q : C → K → Prop) :
    (∀ c i, q c (view i) → accept c i) ↔
    (∀ c k, q c k → safe view accept c k) := by
  constructor
  · intro h c k hq i hi
    exact h c i (hi.symm ▸ hq)
  · intro h c i hq
    exact h c _ hq i rfl

theorem exactIff (view : I → K) (accept : C → I → Prop) :
    (∀ c i, accept c i ↔ safe view accept c (view i)) ↔
    (∀ c i j, view i = view j → (accept c i ↔ accept c j)) := by
  constructor
  · intro h c i j e
    rw [h c i, h c j, e]
  · intro h c i
    exact ⟨fun a j e => (h c j i e).mpr a, fun s => s i rfl⟩

-- A local requirement pulled back through two partial builders.
def need {A B : Type} (f : A → Option B) (g : B → Prop) (a : A) :=
  ∃ b, f a = some b ∧ g b

theorem compose (f : I → Option K) (g : K → Option C) (p : C → Prop) (i : I) :
    need (fun x => (f x).bind g) p i ↔ need f (need g p) i := by
  cases h : f i <;> simp [need, h]

-- Arbitrary labels and arbitrary depth. Pure model, independent of the VM.
inductive Tree (A : Type) where
  | empty
  | node (l : Tree A) (x : A) (r : Tree A)
open Tree
variable {A : Type}

def reflects (f : Tree A → Tree A) :=
  f empty = empty ∧ ∀ l x r, f (node l x r) = node (f r) x (f l)

theorem roundTrip (f : Tree A → Tree A) (h : reflects f) (t : Tree A) :
    f (f t) = t := by
  induction t with
  | empty => rw [h.1, h.1]
  | node l x r il ir => rw [h.2, h.2, il, ir]

def mirror : Tree A → Tree A
  | empty => empty
  | node l x r => node (mirror r) x (mirror l)

theorem mirrorLaw : reflects (mirror (A := A)) := ⟨rfl, fun _ _ _ => rfl⟩

def twice (f : Tree Bool → Tree Bool) := ∀ t, f (f t) = t

theorem lost :
    twice mirror ∧ twice id ∧ reflects (mirror (A := Bool)) ∧
    ¬ reflects (id : Tree Bool → Tree Bool) := by
  refine ⟨roundTrip mirror mirrorLaw, fun _ => rfl, mirrorLaw, ?_⟩
  intro h
  have e := h.2 empty true (node empty false empty)
  cases e

-- Two linear slots can share feasibility constraints. Unary projections
-- restore neither the joint assignments nor their consumer's guarantee.
def marginal (r : Bool → Bool → Prop) :=
  ((fun x => ∃ y, r x y), (fun y => ∃ x, r x y))

theorem correlation :
    marginal (fun x y => x ≠ y) = marginal (fun _ _ => True) ∧
    ¬ (∀ x y : Bool, True → x ≠ y) := by
  constructor
  · apply Prod.ext <;> funext b <;> apply propext <;> cases b <;> simp [marginal, Bool.exists_bool]
  · exact fun h => h true true trivial rfl
end CompositionBoundary
