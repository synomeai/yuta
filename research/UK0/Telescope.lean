import research.UK0.Schema

namespace UK0
open YutaCore YutaUsage
-- A scoped intermediate description, AFTER classifying legal recursive
-- positions. The child motive is open in the child. 'endAt' describes
-- the type of the result at the reconstructed original constructor.
inductive Telescope : Nat → Type where
  | endAt (goal : Term n) : Telescope n
  | field (mode : Mode) (A : Term n) (rest : Telescope (n+1)) : Telescope n
  | child (down : Bool) (A : Term n) (M : Term (n+1))
      (rest : Telescope (n+1)) : Telescope n

-- In the down branch the original field has index 1, never index 0.
def method (σ : Sub n m) : Telescope n → Term m
  | .endAt t => sub σ t
  | .field b A more => .pi .once b (sub σ A) (method (under σ) more)
  | .child false A _ more => .pi .once (.pass .linear) (sub σ A) (method (under σ) more)
  | .child true A M more =>
    .pi .once .index (sub σ A)
      (.pi .once (.pass .linear) (sub (under σ) M) (method (wk ∘ under σ) more))

theorem skipResult (τ : Sub m p) (σ : Sub n m) :
    sub (under (under τ)) ∘ (wk ∘ under σ) = wk ∘ under (sub τ ∘ σ) := by
  rw [← under_comp]
  funext i
  exact sub_wk (under τ) (under σ i)

theorem subMethod (τ : Sub m p) (σ : Sub n m) (t : Telescope n) :
    sub τ (method σ t) = method (sub τ ∘ σ) t := by
  induction t generalizing m p with
  | endAt t => exact sub_sub τ σ t
  | field b A more ih => simp only [method,sub,sub_sub,ih,under_comp]
  | child down A M more ih =>
    cases down <;> simp only [method,sub,sub_sub,ih,skipResult,under_comp]

-- Instantiating a one-constructor dependent two-field method. This
-- proves a type shape and a computation on the motive, not equivalence
-- of full pair and datatype semantics.
def pairRow (b c : Mode) (A : Term n) (B M : Term (n+1)) : Telescope n :=
  .field b A (.field c B (.endAt (expose (.sigma b c A B) M)))

theorem pairShape (b c : Mode) (A : Term n) (B M : Term (n+1)) :
    method Term.var (pairRow b c A B M) =
      .pi .once b A (.pi .once c B (expose (.sigma b c A B) M)) := by
  simp only [method,pairRow,under_var,sub_id]

-- Scope regression with a later type family F : D → Type. Before
-- inserting the result the application is F child = #1 #0 in D, F, child.
def dependentRow : Telescope 2 :=
  .child true (.var 1) (.univ 0)
    (.field .index (.app (.var 1) (.var 0)) (.endAt (.univ 0)))

#guard method Term.var dependentRow ==
  .pi .once .index (.var 1) (.pi .once (.pass .linear) (.univ 0)
    (.pi .once .index (.app (.var 2) (.var 1)) (.univ 0)))
end UK0
