import Std

/-! A recursion interface with data, so that elimination needs no choice.
All computation laws below are propositional. No induction on N is used
to build the eliminator for an arbitrary initial object. -/
namespace Universality

structure Universal {X : Type} (P : X → Prop) where
  val : X
  law : P val
  unique : ∀ y, P y → y = val

structure Counter (N : Type) where
  zero : N
  next : N → N

namespace Counter
variable {N : Type} (C : Counter N)

def Laws {X : Type} (z : X) (s : X → X) (f : N → X) :=
  f C.zero = z ∧ ∀ n, f (C.next n) = s (f n)

abbrev Initial := ∀ (X : Type) (z : X) (s : X → X), Universal (C.Laws z s)

def Rules (P : N → Type) (z : P C.zero) (s : ∀ n, P n → P (C.next n))
    (f : ∀ n, P n) := f C.zero = z ∧ ∀ n, f (C.next n) = s n (f n)

abbrev Elimination := ∀ (P : N → Type) (z : P C.zero) (s : ∀ n, P n → P (C.next n)),
  Universal (C.Rules P z s)

def total {P : N → Type} (s : ∀ n, P n → P (C.next n)) (x : Sigma P) : Sigma P :=
  ⟨C.next x.1,s x.1 x.2⟩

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
  let a := I (Sigma P) ⟨C.zero,z⟩ (C.total s)
  let b := I N C.zero C.next
  have e : Sigma.fst ∘ a.val = id :=
    (b.unique _ ⟨congrArg Sigma.fst a.law.1,fun n => congrArg Sigma.fst (a.law.2 n)⟩).trans
      (b.unique id ⟨rfl,fun _ => rfl⟩).symm
  obtain ⟨g,h⟩ := sectionOf a.val e
  have eq := a.law
  rw [← h] at eq
  refine ⟨g,⟨eq_of_heq (Sigma.mk.inj eq.1).2,
    fun n => eq_of_heq (Sigma.mk.inj (eq.2 n)).2⟩,?_⟩
  intro y hy
  have u := a.unique (fun n => ⟨n,y n⟩)
    ⟨congrArg (Sigma.mk _) hy.1,fun n => congrArg (Sigma.mk _) (hy.2 n)⟩
  funext n
  exact eq_of_heq (Sigma.mk.inj (congrFun (u.trans h.symm) n)).2

def initialOf (E : C.Elimination) : C.Initial :=
  fun X z s => E (fun _ => X) z (fun _ => s)

theorem inductionOf (I : C.Initial) (P : N → Prop) (z : P C.zero)
    (s : ∀ n, P n → P (C.next n)) (n : N) : P n :=
  (C.eliminate I (fun i => PLift (P i)) ⟨z⟩ (fun i x => ⟨s i x.down⟩)).val n |>.down

def nat : Counter Nat := ⟨0,Nat.succ⟩
def standard : nat.Initial := by
  intro X z s
  refine ⟨Nat.rec z (fun _ => s),⟨rfl,fun _ => rfl⟩,?_⟩
  intro f hf
  funext n
  induction n with
  | zero => exact hf.1
  | succ n ih => exact (hf.2 n).trans (congrArg s ih)

-- Every target admits a fold, but the second chain is unconstrained.
def twin : Counter (Nat × Bool) := ⟨(0,false),fun x => (x.1+1,x.2)⟩

theorem weak :
    (∀ (X : Type) (z : X) (s : X → X), ∃ f, twin.Laws z s f) ∧
    ¬ Nonempty twin.Initial := by
  constructor
  · exact fun X z s => ⟨fun x => (standard X z s).val x.1,rfl,fun _ => rfl⟩
  · rintro ⟨I⟩
    have e := twin.inductionOf I (fun x => x.2 = false) rfl (fun _ h => h) (0,true)
    cases e

end Counter
end Universality
