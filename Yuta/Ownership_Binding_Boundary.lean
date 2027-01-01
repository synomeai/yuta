import Yuta.Ownership_Binding_Fundamental
namespace Binding
open Yuta.ResourceBalance

/-- When a prefix is invisible, compare the peak with the suffix,
and require exact return of the prefix's initial reservation. -/
theorem absorbs (a b : Flow) :
    a.seq b = b ↔ a.need = a.give ∧ a.need ≤ b.need := by
  cases a; cases b
  simp only [Flow.seq,Flow.mk.injEq]
  omega

theorem absorbsBill (a b : Bill) :
    seq a b = b ↔ ∀ p, (a p).need = (a p).give ∧ (a p).need ≤ (b p).need := by
  simp only [funext_iff,seq,absorbs]

namespace Code
variable {D G : Type} {A : Ty G} {B : Ty (Ext G A)}

theorem eraseCriterion (s : D → G) (u : Code D (A ∘ s)) (b : Code (Ext G A) B) (d : D) :
    (∀ h, eval (cut s u b) d h = eval (skip s u b) d h) ↔
    ∀ p, (account u d p).need = (account u d p).give ∧
      (account u d p).need ≤ (account b (extend (A := A) s u d) p).need := by
  rw [skip_iff,total,absorbsBill]

/-- Re-evaluating an expression twice instead of sharing its value.
The result family is the same on both sides. -/
def duplicate (t : Code G A) : Code G (fun g => A g × A g) :=
  .map (fun _ p => (p.1,p.2))
    (.bind (B := A ∘ Sigma.fst) t (sub Sigma.fst t))

def share (t : Code G A) : Code G (fun g => A g × A g) :=
  .map (fun _ v => (v,v)) t

theorem duplicateCriterion (t : Code G A) (g : G) :
    (∀ h, eval (duplicate t) g h = eval (share t) g h) ↔
      ∀ p, (account t g p).need = (account t g p).give := by
  rw [indist]
  simp only [duplicate,share,account,plan,natural,append]
  simp [absorbsBill]

/-- Erasure in *all* bodies is stricter. Test just a pure body. -/
theorem eraseAll (s : D → G) (u : Code D (A ∘ s)) (d : D) :
    (∀ (C : Ty (Ext G A)) (b : Code (Ext G A) C) h,
      eval (cut s u b) d h = eval (skip s u b) d h) ↔ account u d = idle := by
  constructor
  · intro all
    let b : Code (Ext G A) (fun _ => Unit) := .ret (fun _ => ())
    have e := (eraseCriterion s u b d).mp (all _ b)
    funext p
    have z : (account u d p).need = (account u d p).give ∧
        (account u d p).need ≤ 0 := e p
    cases r : account u d p with
    | mk i j => rw [r] at z; change i = j ∧ i ≤ 0 at z; simp only [idle,Flow.mk.injEq]; omega
  · intro e C b
    rw [eraseCriterion,e]
    exact fun p => ⟨rfl,Nat.zero_le _⟩

end Code

namespace Counterexamples
open Code

abbrev U (_ : Unit) := Unit
def touch (give : Nat) : Code Unit U := .act (fun _ => ⟨0,1,give⟩) (.ret id)
def one : Heap := fun _ => 1
def empty : Heap := fun _ => 0

theorem sharedOnce :
    (eval (share (touch 0)) () one).isSome = true ∧
    eval (duplicate (touch 0)) () one = none := ⟨rfl,rfl⟩

theorem cannotDrop :
    (∀ h, eval (duplicate (touch 1)) () h = eval (share (touch 1)) () h) ∧
    eval (touch 1) () empty = none ∧ eval (.ret (A := U) id) () empty ≠ none := by
  refine ⟨(duplicateCriterion ..).mpr ?_,rfl,by simp [eval]⟩
  intro p
  by_cases a : p = 0 <;> simp [Code.account,touch,plan,bill,seq,charge,a,idle,Flow.seq]

theorem absorbed :
    let b : Code (Ext Unit U) (fun _ => Unit) := .act (fun _ => ⟨0,1,0⟩) (.ret Sigma.snd)
    ∀ h, eval (cut id (touch 1) b) () h = eval (skip id (touch 1) b) () h := by
  intro b
  apply (eraseCriterion ..).mpr
  intro p
  by_cases a : p = 0 <;> simp [Code.account,b,touch,plan,bill,seq,charge,a,idle,Flow.seq]

/-- No uniform plan with a heap-independent value can represent a
successful read of the current balance. -/
theorem readGap :
    ¬ ∃ t : Code Unit (fun _ => Nat), ∀ h : Heap, eval t () h = some (h 0,h) := by
  rintro ⟨t,e⟩
  have a := ((exactRun ..).mp (e empty)).1
  have b := ((exactRun ..).mp (e one)).1
  exact Nat.zero_ne_one (a.trans b.symm)
end Counterexamples
end Binding
