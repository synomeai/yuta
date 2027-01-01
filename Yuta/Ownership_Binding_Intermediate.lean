import Yuta.Ownership_Binding_Reading

/-! How much of the intermediate assertion can be hidden? The tag is
available to the assertion, not a replacement for the runtime witness. -/
namespace Binding.Intermediate
open Binding.Dynamic
variable {D G H T : Type} {A : Ty G} {B : Ty (Ext G A)}

def via (s : D → G) (u : Run H D (A ∘ s)) (b : Run H (Ext G A) B)
    (P : D → H → Prop) (Q : ∀ d, SumT A B (s d) → H → Prop)
    (tag : ∀ d, A (s d) → H → T) :=
  ∃ R : D → T → Prop, Valid P u (fun d x j => R d (tag d x j)) ∧
    ∀ d x j, R d (tag d x j) → Code.observes (b ⟨s d,x⟩ j) (fun y => Q d ⟨x,y⟩)

/-- It is sufficient and necessary to test the continuation on all
representatives of each reachable class. Only successful prefixes
with an allowed starting state contribute classes. -/
theorem criterion (s : D → G) (u : Run H D (A ∘ s)) (b : Run H (Ext G A) B)
    (P : D → H → Prop) (Q : ∀ d, SumT A B (s d) → H → Prop)
    (tag : ∀ d, A (s d) → H → T) :
    via s u b P Q tag ↔
    (∀ d h, P d h → (u d h).isSome = true) ∧
    ∀ d x j y k, middle (A := A) s u P d x j → tag d x j = tag d y k →
      Code.observes (b ⟨s d,y⟩ k) (fun z => Q d ⟨y,z⟩) := by
  constructor
  · rintro ⟨R,a,c⟩
    constructor
    · intro d h p
      obtain ⟨_,_,e,_⟩ := a d h p
      rw [e]; rfl
    · rintro d x j y k ⟨h,p,e⟩ l
      obtain ⟨v,i,f,r⟩ := a d h p
      rw [e] at f
      cases f
      exact c d y k (l ▸ r)
  · rintro ⟨a,c⟩
    refine ⟨fun d t => ∃ x j, middle (A := A) s u P d x j ∧ tag d x j = t,?_,?_⟩
    · intro d h p
      obtain ⟨⟨x,j⟩,e⟩ := Option.isSome_iff_exists.mp (a d h p)
      exact ⟨x,j,e,x,j,⟨h,p,e⟩,rfl⟩
    · rintro d y k ⟨x,j,g,r⟩
      exact c d x j y k g r

namespace Read
open Binding.Reading

def matchesCell (_ : Unit) (x : Nat) (h : State) := decide (h.1 = some x)

/-- For this concrete cut every reachable pair has matching cell and
length, and every other pair makes the suffix fail. -/
theorem exactTag (tag : Unit → Nat → State → T) :
    via (A := Index) id read consume pre post tag ↔
    ∀ g x j y k, tag g x j = tag g y k → (linked g x j ↔ linked g y k) := by
  constructor
  · rintro ⟨R,a,c⟩
    have d := uniqueMiddle _ a c
    intro g x j y k e
    rw [← d]
    simp [e]
  · intro e
    refine ⟨fun g t => ∃ x h, linked g x h ∧ tag g x h = t,?_,?_⟩
    · intro g h p
      obtain ⟨v,j,d,q⟩ := first g h p
      exact ⟨v,j,d,v,j,q,rfl⟩
    · rintro g y k ⟨x,j,q,i⟩
      exact second g y k ((e g x j y k i).mp q)

theorem oneBit : via (A := Index) id read consume pre post matchesCell := by
  apply (exactTag _).mpr
  simp [matchesCell,linked]

theorem constantFails : ¬ via (A := Index) id read consume pre post (fun _ _ _ => ()) := by
  intro h
  have bad := (exactTag _).mp h () 0 (some 0,0) 1 (some 0,0) rfl
  exact Nat.zero_ne_one (Option.some.inj (bad.mp rfl))

theorem valueAlone (f : Nat → T)
    (ok : via (A := Index) id read consume pre post (fun _ x _ => f x)) :
    Function.Injective f := by
  intro x y d
  have eq := (exactTag _).mp ok () x (some x,0) y (some x,0) d
  exact Option.some.inj (eq.mp rfl)
end Read
end Binding.Intermediate
