import research.UK0.Elimination
namespace UK2.Basis
set_option autoImplicit false

-- A family with one constructor at the distinguished index. No Eq.rec
-- in the definition of its transport or computation rule.
inductive Path {A : Type} (a : A) : A → Type where
  | base : Path a a

variable {A : Type} {a b : A}
noncomputable def move (P : A → Type) (p : Path a b) (x : P a) : P b :=
  Path.rec (motive := fun y _ => P y) x p

theorem compute (P : A → Type) (x : P a) :
    move P (.base : Path a a) x = x := rfl

theorem identifies (p : Path a b) : a = b :=
  Path.rec (motive := fun y _ => a = y) rfl p

-- The projection must be uniform over indices. No equality of the
-- resource vector follows from transport without the same assumption.
theorem project {R : Type} (P : A → Type) (view : ∀ i, P i → R)
    (p : Path a b) (x : P a) : view b (move P p x) = view a x := by
  cases p
  rfl

-- Erasing the index constraint and retaining only a tag lets an
-- impossible transport inhabit the same constructor layout.
theorem tagOnly : ¬ Nonempty (∀ (P : Bool → Type), Unit → P false → P true) := by
  rintro ⟨f⟩
  apply Empty.elim
  exact f (fun b => if b then Empty else Unit) () ()

-- A nondependent observation of endpoints does not determine a method
-- on proofs: the extra inhabitant has no branch.
theorem extraProof : ¬ Nonempty (∀ P : Bool → Type, P false → ∀ p, P p) := by
  rintro ⟨f⟩
  apply Empty.elim
  exact f (fun b => if b then Empty else Unit) () true

-- A linear capture shared by recursive calls must balance in every
-- branch. A leaf needs one local use, unary descent zero, binary fails.
theorem capture (children : Nat) :
    (∃ localUses : Nat, localUses + children = 1) ↔ children ≤ 1 := by
  constructor
  · rintro ⟨k,h⟩; omega
  · intro h; exact ⟨1-children,by omega⟩

theorem eraseCriterion {X Y : Type} (erase : X → Y) (observe : X → Nat) :
    (∃ g : Y → Nat, ∀ x, g (erase x) = observe x) ↔
    ∀ x y, erase x = erase y → observe x = observe y := by
  constructor
  · rintro ⟨g,h⟩ x y e
    rw [← h x,← h y,e]
  · intro h
    classical
    refine ⟨fun y => if p : ∃ x, erase x = y then observe p.choose else 0,?_⟩
    intro x
    have p : ∃ t, erase t = erase x := ⟨x,rfl⟩
    dsimp only
    rw [dite_eq_left p]
    exact h _ _ p.choose_spec

theorem proofLeak : ¬ ∃ g : Unit → Nat, ∀ b : Bool, g () = b.toNat := by
  rintro ⟨g,h⟩
  have bad := (h false).symm.trans (h true)
  contradiction

#print axioms project
#print axioms identifies
#print axioms eraseCriterion
#print axioms capture
#print axioms UK0.onlyRoutes
#print axioms UK0.erasedDistinct
end UK2.Basis
#print axioms UK2.Basis.compute
#print axioms UK2.Basis.tagOnly
#print axioms UK2.Basis.extraProof
#print axioms UK2.Basis.proofLeak
