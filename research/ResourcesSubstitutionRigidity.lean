/-! No import from yuta. Observe natural numbers modulo a relation
compatible with extending a test by one position and retracting one
position (truncated at the empty test). Neither mode nor grade is input. -/
namespace Yuta.Rigidity

structure Test where
  same : Nat → Nat → Prop
  eqv : Equivalence same
  extend : ∀ {x y}, same x y → same (x+1) (y+1)
  retract : ∀ {x y}, same x y → same (x-1) (y-1)

variable (T : Test)

theorem decrease {x y} (h : T.same x y) (n) : T.same (x-n) (y-n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simpa only [Nat.sub_sub] using T.retract ih

theorem collision {x y} (h : T.same x y) (ne : x ≠ y) : T.same 0 1 := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · simpa only [show x-(y-1) = 0 by omega,show y-(y-1) = 1 by omega] using decrease T h (y-1)
  · simpa only [show y-(x-1) = 0 by omega,show x-(x-1) = 1 by omega] using
      decrease T (T.eqv.symm h) (x-1)

theorem trivialize (h : T.same 0 1) (x y) : T.same x y := by
  have all (a) : T.same 0 a := by
    induction a with
    | zero => exact T.eqv.refl _
    | succ a ih => exact T.eqv.trans h (T.extend ih)
  exact T.eqv.trans (T.eqv.symm (all x)) (all y)

theorem dichotomy (x y : Nat) :
    T.same x y ↔ x = y ∨ T.same 0 1 := by
  constructor
  · intro h
    by_cases e : x = y
    · exact .inl e
    · exact .inr (collision T h e)
  · rintro (rfl|h)
    · exact T.eqv.refl _
    · exact trivialize T h _ _

theorem structural :
    (T.same 1 2 ↔ T.same 1 0) ∧ (T.same 1 0 ↔ ∀ n, T.same 1 n) := by
  constructor
  · rw [dichotomy T 1 2,dichotomy T 1 0]; simp
  · exact ⟨fun e => trivialize T (T.eqv.symm e) 1,fun p => p 0⟩

def discrete : Test := ⟨Eq, ⟨fun _ => rfl,Eq.symm,Eq.trans⟩,
  fun h => congrArg (·+1) h,fun h => congrArg (·-1) h⟩
def blind : Test := ⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩,
  fun _ => trivial,fun _ => trivial⟩

/-- Extension and multiplication by every substitution multiplicity
still permit a third system. Parity also permits cycles. -/
abbrev nonzero (x y : Nat) := x = 0 ↔ y = 0
def parity (x y : Nat) := x % 2 = y % 2
abbrev fuse (x y : Nat) := x-1 = y-1

theorem noRetract :
    Equivalence nonzero ∧
    (∀ x y z, nonzero x y → nonzero (x+z) (y+z) ∧ nonzero (x*z) (y*z)) ∧
    nonzero 1 2 ∧ ¬ nonzero 1 0 := by
  refine ⟨⟨fun _ => Iff.rfl,Iff.symm,Iff.trans⟩,?_,by decide,by decide⟩
  intro x y z e
  simp only [nonzero,Nat.add_eq_zero_iff,Nat.mul_eq_zero] at *
  simp [e]

theorem noExtension :
    Equivalence fuse ∧ (∀ x y, fuse x y → fuse (x-1) (y-1)) ∧
    fuse 1 0 ∧ ¬ fuse 1 2 := by
  exact ⟨⟨fun _ => rfl,Eq.symm,Eq.trans⟩,
    fun _ _ e => congrArg (·-1) e,by decide,by decide⟩

theorem periodic :
    (∀ x y, parity (x+1) (y+1) ↔ parity x y) ∧
    parity 1 3 ∧ ¬ parity 1 2 ∧ ¬ parity 1 0 := by
  unfold parity; exact ⟨by intros; omega,by decide,by decide,by decide⟩

end Yuta.Rigidity
