import research.Information
import research.Residual

/-! B3.2h. The messages are the remaining functions on the other
inputs. A local cost model is a separate argument. -/
namespace ResidualPlan
variable {A B C Y M N : Type}

open Yuta.Information (Image emit decode_iff Factors Keeps Uniform together)

-- Any implementation using a single message must refine this partition.
theorem lower (f : A → B → Y) (enc : A → M) (read : M → B → Y)
    (ok : ∀ a b, read (enc a) b = f a b) : Keeps enc f :=
  Factors.keeps (show Factors f enc from ⟨read,fun a => funext (ok a)⟩)

section Merge
variable (f : A → B → C → Y)
def right (b : B) (a : A) := f a b
def joint (ab : A × B) := f ab.1 ab.2

-- The context for one child includes the entire sibling, plus the
-- surrounding environment. No access to the original inputs at the join.
noncomputable def merge (u : A → M) (v : B → N)
    (l : Image u) (r : Image v) : Image (joint f) :=
  emit (joint f) (l.property.choose,r.property.choose)

theorem localLaw {u : A → M} {v : B → N}
    (left : Keeps u f) (rightSide : Keeps v (right f)) (x : A) (y : B) :
    merge f u v (emit u x) (emit v y) = emit (joint f) (x,y) := by
  let l := emit u x
  let r := emit v y
  apply Subtype.ext
  change f l.property.choose r.property.choose = f x y
  rw [left _ x l.property.choose_spec]
  exact congrFun (rightSide _ y r.property.choose_spec) x

-- Both lower bounds hold simultaneously for any independent senders.
theorem independent (u : A → M) (v : B → N) (join : M → N → C → Y)
    (ok : ∀ a b c, join (u a) (v b) c = f a b c) :
    Keeps u f ∧ Keeps v (right f) :=
  ⟨lower f u (fun m b => join m (v b)) (fun a b => funext (ok a b)),
   lower (right f) v (fun n a => join (u a) n) (fun b a => funext (ok a b))⟩

/-- On reachable messages the two lower bounds are also sufficient.
No default result for unreachable pairs is needed. -/
theorem independent_iff (u : A → M) (v : B → N) :
    (∃ join : Image u → Image v → C → Y,
      ∀ a b c, join (emit u a) (emit v b) c = f a b c) ↔
    Keeps u f ∧ Keeps v (right f) := by
  constructor
  · rintro ⟨join,ok⟩
    obtain ⟨l,r⟩ := independent f (emit u) (emit v) join ok
    exact ⟨fun a b h => l a b (Subtype.ext h), fun a b h => r a b (Subtype.ext h)⟩
  · rintro ⟨l,r⟩
    refine ⟨fun a b => (merge f u v a b).val, fun a b c => ?_⟩
    exact congrArg (fun m => m.val c) (localLaw f l r a b)

end Merge

-- Migration is possible on reachable states precisely when old equality
-- implies new equality. For several promised upgrades use the joint key.
theorem jointMinimal {I : Type} (u : A → M) (v : I → A → N) :
    (∀ i, Factors (v i) (emit u)) ↔ Factors (fun a i => v i a) (emit u) := by
  exact (forall_congr' fun i => decode_iff u (v i)).trans
    ((together u v).symm.trans (decode_iff u (fun a i => v i a)).symm)

-- Selecting one deterministic outcome for every input gives a common
-- witness for every cut. Independently selecting one at each cut does not.
theorem chooseOnce (allow : A → B → Y → Prop) (u : A → M) (v : B → N) :
    (∃ join : M → N → Y, ∀ a b, allow a b (join (u a) (v b))) ↔
    ∃ f : A → B → Y, (∀ a b, allow a b (f a b)) ∧
      ∃ join : M → N → Y, ∀ a b, join (u a) (v b) = f a b := by
  constructor
  · rintro ⟨j,h⟩; exact ⟨fun a b => j (u a) (v b),h,j,fun _ _ => rfl⟩
  · rintro ⟨f,h,j,eq⟩; exact ⟨j,fun a b => by rw [eq]; exact h a b⟩

def agree (a b y : Bool) := a = b → y = a
theorem incompatibleCuts :
    (∀ a b, agree a b a) ∧ (∀ a b, agree a b b) ∧ ¬ ∃ y, ∀ a b, agree a b y := by
  refine ⟨fun _ _ _ => rfl,fun _ _ h => h.symm,?_⟩
  rintro ⟨y,h⟩
  exact Bool.noConfusion ((h true true rfl).symm.trans (h false false rfl))

-- A bottom-up lower-bound certificate applies to every allowed binary
-- decomposition, including sequential plans (one fresh input per split).
variable {I : Type} (leaf : I → Prop) (split : I → I → I → Prop)
  (cost : I → I → I → Nat)
inductive Plan : I → Nat → Prop where
  | input : leaf i → Plan i 0
  | node : split i j k → Plan j a → Plan k b → Plan i (a+b+cost i j k)

theorem bellman (bound : I → Nat)
    (base : ∀ i, leaf i → bound i = 0)
    (step : ∀ i j k, split i j k → bound i ≤ bound j + bound k + cost i j k)
    {i n} (p : Plan leaf split cost i n) : bound i ≤ n := by
  induction p with
  | input h => exact Nat.le_of_eq (base _ h)
  | node h _ _ l r => exact Nat.le_trans (step _ _ _ h) (Nat.add_le_add_right (Nat.add_le_add l r) _)

-- A single old message can hand off to each promised future operation
-- precisely when none of its collisions is observable by those clients.
theorem portable {I : Type} (old : A → M) (future : I → A → B → Y) :
    (∃ adapt : Image old → I → B → Y,
      ∀ a, adapt (emit old a) = fun i => future i a) ↔
    ∀ a b, old a = old b → ∀ i r, future i a r = future i b r := by
  simpa only [Factors, Uniform, Keeps, funext_iff] using
    decode_iff old (fun a i => future i a)

-- Correlated inputs invalidate the full-product lower bound. An XOR
-- observed only on the diagonal needs no information at all.
theorem diagonal :
    (∀ x : Bool, (x ^^ x) = false) ∧
    ¬ ∃ read : Unit → Bool → Bool, ∀ x y : Bool, read () y = (x ^^ y) := by
  refine ⟨by decide,?_⟩
  rintro ⟨read,h⟩
  have p : read () false = true := h true false
  have q : read () false = false := h false false
  rw [p] at q; contradiction

-- For an equality test every distinct partial word on one side demands
-- a distinct one-way message. The other party can test the first word.
theorem equalityBarrier (enc : A → M) (accept : M → A → Prop)
    (law : ∀ x y, accept (enc x) y ↔ x = y) : Function.Injective enc := by
  intro x y eq
  have index := Residual.kernel (@id A) id (fun a => ⟨a,rfl⟩)
  exact (index.answers_iff enc).mp (fun q => ⟨fun m => accept m q,fun a => law a q⟩) x y eq

-- Fixed child interfaces: increasing any cost cannot improve the parent.
structure Score where
  width : Nat
  wire : Nat
  rows : Nat
  depth : Nat

def Better (a b : Score) := a.width ≤ b.width ∧ a.wire ≤ b.wire ∧
  a.rows ≤ b.rows ∧ a.depth ≤ b.depth

def combine (x y entries : Nat) (a b : Score) : Score :=
  ⟨max (max x y) (max a.width b.width), x+y+a.wire+b.wire,
    entries+a.rows+b.rows, 1+max a.depth b.depth⟩

theorem prune (x y n : Nat) {a b a' b' : Score} (l : Better a a') (r : Better b b') :
    Better (combine x y n a b) (combine x y n a' b') := by
  unfold Better at *
  simp only [combine]
  omega

end ResidualPlan
