import Std

/-! A recursion interface with data, so that elimination needs no choice.
All computation laws below are propositional. No induction on N is used
to build the eliminator for an arbitrary initial object. -/
namespace Universality

structure Counter (N : Type) where
  zero : N
  next : N → N

namespace Counter
variable {N : Type} (C : Counter N)

def Rules (P : N → Type) (z : P C.zero) (s : ∀ n, P n → P (C.next n))
    (f : ∀ n, P n) := f C.zero = z ∧ ∀ n, f (C.next n) = s n (f n)

/-- A fold for each target and rigidity of the source suffice.
Uniqueness for arbitrary targets follows from dependent elimination. -/
structure Initial where
  fold : ∀ (X : Type) (z : X) (s : X → X), {f // C.Rules (fun _ => X) z (fun _ => s) f}
  rigid : ∀ f, C.Rules (fun _ => N) C.zero (fun _ => C.next) f → f = id

-- A dependent solution needs only the equations. Uniqueness follows below.
abbrev Elimination := ∀ (P : N → Type) (z : P C.zero) (s : ∀ n, P n → P (C.next n)),
  {f // C.Rules P z s f}

/-- Split a map over the identity without assuming definitional equality. -/
def sectionOf {P : N → Type} (f : N → Sigma P) (h : Sigma.fst ∘ f = id) :
    {g : (∀ n, P n) // (fun n => Sigma.mk n (g n)) = f} := by
  have split (r : N → N) (x : ∀ n, P (r n)) (e : r = id) :
      {g : (∀ n, P n) // (fun n => Sigma.mk n (g n)) = fun n => Sigma.mk (r n) (x n)} := by
    subst r
    exact ⟨x,rfl⟩
  exact split _ (fun n => (f n).2) h

def eliminate (I : C.Initial) : C.Elimination := by
  intro P z s
  let a := I.fold (Sigma P) ⟨C.zero,z⟩ (fun x => ⟨C.next x.1,s x.1 x.2⟩)
  have e : Sigma.fst ∘ a.val = id :=
    I.rigid _ ⟨congrArg Sigma.fst a.property.1,fun n => congrArg Sigma.fst (a.property.2 n)⟩
  obtain ⟨g,h⟩ := sectionOf a.val e
  have eq := a.property
  rw [← h] at eq
  exact ⟨g,eq_of_heq (Sigma.mk.inj eq.1).2,
    fun n => eq_of_heq (Sigma.mk.inj (eq.2 n)).2⟩

theorem inductionOf (E : C.Elimination) (P : N → Prop) (z : P C.zero)
    (s : ∀ n, P n → P (C.next n)) (n : N) : P n :=
  (E (fun i => PLift (P i)) ⟨z⟩ (fun i x => ⟨s i x.down⟩)).val n |>.down

theorem rules_unique (E : C.Elimination) {P : N → Type} {z : P C.zero}
    {s : ∀ n, P n → P (C.next n)} {f g : ∀ n, P n}
    (h : C.Rules P z s f) (k : C.Rules P z s g) : f = g :=
  funext (C.inductionOf E (fun n => f n = g n) (h.1.trans k.1.symm)
    fun n ih => (h.2 n).trans ((congrArg (s n) ih).trans (k.2 n).symm))

def initialOf (E : C.Elimination) : C.Initial where
  fold X z s := E (fun _ => X) z (fun _ => s)
  rigid _ h := C.rules_unique E h ⟨rfl,fun _ => rfl⟩

def nat : Counter Nat := ⟨0,Nat.succ⟩
def standard : nat.Initial :=
  nat.initialOf fun P z s => ⟨Nat.rec (motive := P) z s,rfl,fun _ => rfl⟩

-- Every target admits a fold, but the second chain is unconstrained.
def twin : Counter (Nat × Bool) := ⟨(0,false),fun x => (x.1+1,x.2)⟩

theorem weak :
    (∀ (X : Type) (z : X) (s : X → X), ∃ f, twin.Rules (fun _ => X) z (fun _ => s) f) ∧
    ¬ Nonempty twin.Initial := by
  constructor
  · exact fun X z s => ⟨fun x => (standard.fold X z s).val x.1,rfl,fun _ => rfl⟩
  · rintro ⟨I⟩
    have e := twin.inductionOf (twin.eliminate I) (fun x => x.2 = false) rfl (fun _ h => h) (0,true)
    cases e

end Counter
end Universality
