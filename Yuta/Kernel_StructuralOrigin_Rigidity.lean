/-! No import from yuta. Observe natural numbers modulo a relation
compatible with extending a test by one position and retracting one
position (truncated at the empty test). Neither mode nor grade is input. -/
namespace Yuta.Rigidity

structure Forward where
  R : Nat → Nat → Prop
  empty : R 0 0
  common : ∀ {x y z}, R x z → R y z → R x y
  step : ∀ {x y}, R x y → R (x+1) (y+1)

namespace Forward
variable (F : Forward)

theorem shift {a b} (h : F.R a b) (k : Nat) : F.R (a+k) (b+k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact F.step ih

/-- The empty observation and extension give every diagonal.
Comparing two returns to a common target then gives equivalence. -/
theorem eqv : Equivalence F.R := by
  have refl : ∀ x, F.R x x := by
    intro x
    induction x with
    | zero => exact F.empty
    | succ x ih => exact F.step ih
  have symm : ∀ {x y}, F.R x y → F.R y x := fun h => F.common (refl _) h
  exact ⟨refl,symm,fun h k => F.common h (symm k)⟩

theorem scale {a b} (h : F.R a b) (k : Nat) : F.R (a*k) (b*k) := by
  induction k with
  | zero => exact F.eqv.refl _
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    apply F.eqv.trans (F.shift ih a)
    rw [Nat.add_comm _ a,Nat.add_comm _ b]
    exact F.shift h _

theorem free (h : F.R 1 0) (n) : F.R 1 n := by
  induction n with
  | zero => exact h
  | succ n ih => exact F.eqv.trans (F.eqv.symm (F.step h)) (F.step ih)

end Forward

structure Test extends Forward where
  retract : ∀ {x y}, R x y → R (x-1) (y-1)

variable (T : Test)

theorem decrease {x y} (h : T.R x y) (n) : T.R (x-n) (y-n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simpa only [Nat.sub_sub] using T.retract ih

theorem collision {x y} (h : T.R x y) (ne : x ≠ y) : T.R 0 1 := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · simpa only [show x-(y-1) = 0 by omega,show y-(y-1) = 1 by omega] using decrease T h (y-1)
  · simpa only [show y-(x-1) = 0 by omega,show x-(x-1) = 1 by omega] using
      decrease T (T.eqv.symm h) (x-1)

theorem trivialize (h : T.R 0 1) (x y) : T.R x y :=
  let all := T.free (T.eqv.symm h)
  T.eqv.trans (T.eqv.symm (all x)) (all y)

theorem dichotomy (x y : Nat) :
    T.R x y ↔ x = y ∨ T.R 0 1 := by
  constructor
  · intro h
    by_cases e : x = y
    · exact .inl e
    · exact .inr (collision T h e)
  · rintro (rfl|h)
    · exact T.eqv.refl _
    · exact trivialize T h _ _

theorem structural :
    (T.R 1 2 ↔ T.R 1 0) ∧ (T.R 1 0 ↔ ∀ n, T.R 1 n) := by
  constructor
  · rw [dichotomy T 1 2,dichotomy T 1 0]; simp
  · exact ⟨fun e => trivialize T (T.eqv.symm e) 1,fun p => p 0⟩

def discrete : Test where
  R := Eq
  empty := rfl
  common h k := h.trans k.symm
  step h := congrArg (·+1) h
  retract h := congrArg (·-1) h

def blind : Test where
  R _ _ := True
  empty := trivial
  common _ _ := trivial
  step _ := trivial
  retract _ := trivial

/-- Extension and multiplication by every substitution multiplicity
still permit a third system. -/
theorem noRetract :
    let nonzero := fun x y : Nat => x = 0 ↔ y = 0
    Equivalence nonzero ∧
    (∀ x y z, nonzero x y → nonzero (x+z) (y+z) ∧ nonzero (x*z) (y*z)) ∧
    nonzero 1 2 ∧ ¬ nonzero 1 0 := by
  intro nonzero
  refine ⟨⟨fun _ => Iff.rfl,Iff.symm,Iff.trans⟩,?_,by decide,by decide⟩
  intro x y z e
  simp only [nonzero,Nat.add_eq_zero_iff,Nat.mul_eq_zero] at *
  simp [e]

theorem noExtension :
    let fuse := fun x y : Nat => x-1 = y-1
    Equivalence fuse ∧ (∀ x y, fuse x y → fuse (x-1) (y-1)) ∧
    fuse 1 0 ∧ ¬ fuse 1 2 := by
  intro fuse
  exact ⟨⟨fun _ => rfl,Eq.symm,Eq.trans⟩,
    fun _ _ e => congrArg (·-1) e,by decide,by decide⟩

theorem periodic :
    let parity := fun x y : Nat => x % 2 = y % 2
    (∀ x y, parity (x+1) (y+1) ↔ parity x y) ∧
    parity 1 3 ∧ ¬ parity 1 2 ∧ ¬ parity 1 0 := by
  dsimp
  exact ⟨by intros; omega,by decide,by decide,by decide⟩

end Yuta.Rigidity
