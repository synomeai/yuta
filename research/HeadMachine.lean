import research.Strategy

namespace Yuta.K2.Conv.HeadMachine
open Mixed K1 Strategy

structure State (n : Nat) where
  focus : Term n
  stack : List (Term n)

def load (s : State n) := s.stack.foldl Term.app s.focus

-- The machine stops at a free variable. Charges before that point describe
-- remaining demand, not a count of physical reads or CPU instructions.
inductive Move : State n → State n → Prop where
  | push : Move ⟨.app f x,ks⟩ ⟨f,x::ks⟩
  | pop : Move ⟨.lam k b A t,x::ks⟩ ⟨inst t x,ks⟩

inductive Run : State n → State n → Prop where
  | halt : Run s s
  | more : Move s r → Run r t → Run s t

variable {n : Nat} {Γ : Ctx n} {s r : State n} {A : Term n} {d : Demand n} {p : Plan n}

theorem liftHead {t u : Term n} (h : Head t b u) (args : List (Term n)) :
    Head (args.foldl Term.app t) b (args.foldl Term.app u) := by
  induction args generalizing t u with
  | nil => exact h
  | cons _ _ ih => exact ih (.fn h)

theorem path (h : Run s r) : ∃ k, Heads (load s) k (load r) := by
  induction h with
  | halt => exact ⟨0,.refl⟩
  | more m _ ih =>
    obtain ⟨_,tail⟩ := ih
    cases m with
    | push => exact ⟨_,tail⟩
    | pop => exact ⟨_,.more (liftHead .beta _) tail⟩

theorem remaining (h : Run s r) (src : Summary Γ (load s) A d p) :
    ∃ B e q, Summary Γ (load r) B e q ∧ Below e d ∧
      (∀ i, rank (runtime (e i)) ≤ rank (runtime (d i))) ∧
      ∀ i, modes Γ i = .linear ∨ modes Γ i = .erased → e i = d i := by
  obtain ⟨_,trace⟩ := path h
  suffices ∀ {x y : Term n} {k} {a v z}, Heads x k y → Summary Γ x a v z →
      ∃ B e q, Summary Γ y B e q ∧ Below e v from by
    obtain ⟨_,_,_,g,l⟩ := this trace src
    refine ⟨_,_,_,g,l,fun i => l i 1,?_⟩
    intro i lin
    exact (Within.exact (fun c => ⟨g.ok.1 i c,g.ok.2 i c⟩) lin).trans
      (Within.exact (fun c => ⟨src.ok.1 i c,src.ok.2 i c⟩) lin).symm
  intro x y k a v z steps start
  induction steps generalizing a v z with
  | refl => exact ⟨_,_,_,start,fun _ _ => Nat.le_refl _⟩
  | more step _ ih =>
    obtain ⟨_,_,_,ty,_,f,o,l,_⟩ := step.preserve start.typed start.flow
      (extra := fun _ => 0) (by simpa only [Framed,Rig.za] using start.ok)
    obtain ⟨_,_,_,g,l'⟩ := ih ⟨start.context,ty,f,by simpa only [Framed,Rig.za] using o⟩
    exact ⟨_,_,_,g,l'.trans l⟩

theorem focusBound {xs : List (Term n)} {t : Term n}
    (h : Flow Γ (xs.foldl Term.app t) d p) : ∃ u q, Flow Γ t u q ∧ Below u d := by
  induction xs generalizing t with
  | nil => exact ⟨_,_,h,fun _ _ => Nat.le_refl _⟩
  | cons _ _ ih =>
    obtain ⟨_,_,f,l⟩ := ih h
    cases f with
    | app _ _ g _ =>
      refine ⟨_,_,g,Below.trans ?_ l⟩
      intro i c
      have a (x y : Q) : rank x ≤ rank (x + y) := by cases x <;> cases y <;> decide
      exact a _ _

theorem lookupLive {i : Fin n} {xs : List (Term n)}
    (h : Run s ⟨.var i,xs⟩) (src : Summary Γ (load s) A d p) :
    runtime (d i) ≠ 0 ∧ live (modes Γ i) = true := by
  obtain ⟨_,_,_,g,l,_⟩ := remaining h src
  obtain ⟨_,_,f,z⟩ := focusBound (xs := xs) (t := .var i) g.flow
  cases f
  have b := (z.trans l) i 1
  have nz : (d i).get 1 ≠ 0 := by
    intro eq
    simp [basis,eq] at b
    contradiction
  refine ⟨nz,?_⟩
  cases e : live (modes Γ i) with
  | false => exact (nz (visibleUpper src.ok.2 i e)).elim
  | true => rfl

end Yuta.K2.Conv.HeadMachine
