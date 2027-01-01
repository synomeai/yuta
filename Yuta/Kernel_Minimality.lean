import Init

/-! Compare candidates by inclusion of the facts they retain. No order
on the representation itself, finiteness or monotonicity is assumed. -/
namespace Yuta.Minimality
-- Opt in to inclusion only for predicates. A candidate may have several
-- representations, so no order instance is imposed on its type.
namespace Facts
scoped instance {I : Type} : LE (I → Prop) := ⟨fun p q => ∀ i, p i → q i⟩
scoped instance {I : Type} : Std.IsPartialOrder (I → Prop) where
  le_refl _ _ h := h
  le_trans _ _ _ f g i h := g i (f i h)
  le_antisymm _ _ f g := funext fun i => propext ⟨f i,g i⟩
end Facts

open scoped Facts
variable {C I : Type} (ok : C → Prop) (has : C → I → Prop)

def required (i : I) := ∀ c, ok c → has c i

/-- A class is specified by a conjunction of tests exactly when every
candidate satisfying its common requirements already belongs to it. -/
theorem expressible :
    (∃ need : I → Prop, ∀ c, ok c ↔ need ≤ has c) ↔
    ∀ c, required ok has ≤ has c → ok c := by
  constructor
  · rintro ⟨need,h⟩ c a
    exact (h c).mpr fun i e => a i fun d hd => (h d).mp hd i e
  · exact fun h => ⟨required ok has, fun c => ⟨fun hc _ r => r c hc, h c⟩⟩

def Least (c : C) := ok c ∧ ∀ d, ok d → has c ≤ has d

/-- The intersection must be realizable by a *successful* candidate. -/
theorem least_iff (c : C) :
    Least ok has c ↔ ok c ∧ ∀ i, has c i ↔ required ok has i :=
  ⟨fun ⟨h,l⟩ => ⟨h,fun i => ⟨fun p d k => l d k i p,fun r => r c h⟩⟩,
   fun ⟨h,e⟩ => ⟨h,fun d k i p => (e i).mp p d k⟩⟩

section
variable {ok has} {c d : C} {other : C → Prop}

theorem Least.iff_required (l : Least ok has c) (i : I) :
    has c i ↔ required ok has i := ((least_iff ..).mp l).2 i

/-- Changing the admissible candidates without changing the least witness
preserves exactly the required facts. -/
theorem Least.required_congr (l : Least ok has c) (r : Least other has c) (i : I) :
    required ok has i ↔ required other has i :=
  (l.iff_required i).symm.trans (r.iff_required i)

/-- Under a stronger specification only admissibility needs rechecking. -/
theorem Least.strengthen (l : Least ok has c) (sub : ∀ x, other x → ok x) :
    Least other has c ↔ other c :=
  ⟨And.left,fun h => ⟨h,fun x hx => l.2 x (sub x hx)⟩⟩

theorem Least.facts_eq (l : Least ok has c) (r : Least ok has d) :
    has c = has d := Std.IsPartialOrder.le_antisymm _ _ (l.2 d r.1) (r.2 c l.1)
end

/-- A candidate admitting the most cases excludes the fewest. This
direction needs no converse from double negation. -/
theorem exclusions (accept : C → I → Prop) {c : C} (good : ok c)
    (upper : ∀ d, ok d → accept d ≤ accept c) :
    Least ok (fun d i => ¬ accept d i) c :=
  ⟨good,fun d hd i no yes => no (upper d hd i yes)⟩

/-- A demand can be given independently of the intersection.
Its realization provides one witness against every unnecessary fact. -/
theorem realize (need : I → Prop) (c : C)
    (spec : ∀ d, ok d ↔ ∀ i, need i → has d i)
    (exactly : ∀ i, has c i ↔ need i) :
    Least ok has c ∧ ∀ i, required ok has i ↔ need i := by
  have h := (spec c).mpr fun i => (exactly i).mpr
  have l : Least ok has c :=
    ⟨h,fun d k i p => (spec d).mp k i ((exactly i).mp p)⟩
  exact ⟨l,fun i => (l.iff_required i).symm.trans (exactly i)⟩

/-- For independent choices of evidence the least solution composes.
Coupled constraints must be checked again on the combined candidate. -/
theorem product {B J : Type} {safe : B → Prop} {keeps : B → J → Prop}
    {c : C} {b : B} (p : Least ok has c) (q : Least safe keeps b) :
    Least (fun x : C × B => ok x.1 ∧ safe x.2)
      (fun x => Sum.elim (has x.1) (keeps x.2)) (c,b) := by
  refine ⟨⟨p.1,q.1⟩,fun x h i => ?_⟩
  cases i with
  | inl i => exact p.2 _ h.1 i
  | inr j => exact q.2 _ h.2 j

section
variable {A : Type} (allow : A → Prop) (valid : A → C → Prop) (best : A → C)
    (localBest : ∀ a, allow a → Least (valid a) has (best a))
include localBest

/-- A selected alternative is globally least if its local minimum is
below every other allowed local minimum. -/
theorem least_of_choice {a : A} (ha : allow a)
    (lower : ∀ b, allow b → has (best a) ≤ has (best b)) :
    Least (fun d => ∃ b, allow b ∧ valid b d) has (best a) :=
  ⟨⟨a,ha,(localBest a ha).1⟩,fun d ⟨b,hb,k⟩ i z =>
    (localBest b hb).2 d k i (lower b hb i z)⟩

/-- In particular an empty family never yields a successful empty solution. -/
theorem alternatives :
    (∃ c, Least (fun d => ∃ a, allow a ∧ valid a d) has c) ↔
    ∃ a, allow a ∧ ∀ b, allow b → has (best a) ≤ has (best b) := by
  constructor
  · rintro ⟨c,⟨a,ha,h⟩,lower⟩
    exact ⟨a,ha,fun b hb i k => lower _ ⟨b,hb,(localBest b hb).1⟩ i ((localBest a ha).2 c h i k)⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨_,least_of_choice has allow valid best localBest ha h⟩

/-- One fixed candidate for every allowed case. Unlike alternatives,
all cases must accept it. The empty family admits any candidate. -/
theorem common_iff [Nonempty C] (ext : Function.Injective has) :
    (∃ c, ∀ a, allow a → Least (valid a) has c) ↔
      ∀ a, allow a → ∀ b, allow b → best a = best b := by
  constructor
  · rintro ⟨c,h⟩ a ha b hb
    have eq (x) (hx : allow x) := ext ((localBest x hx).facts_eq (h x hx))
    exact (eq a ha).trans (eq b hb).symm
  · intro same
    by_cases any : ∃ a, allow a
    · obtain ⟨a,ha⟩ := any
      exact ⟨best a,fun b hb => (same a ha b hb).symm ▸ localBest b hb⟩
    · obtain ⟨c⟩ := ‹Nonempty C›
      exact ⟨c,fun a ha => (any ⟨a,ha⟩).elim⟩
end

end Yuta.Minimality
