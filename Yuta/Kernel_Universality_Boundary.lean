import Yuta.Kernel_CompositionOrigin_Relation
import Yuta.Kernel_GeneratedCounts
import Yuta.Kernel_Universality_Vectors

/-! A weakest precondition is not necessarily a least allocation.
Serial iteration and structural arities have independent models. -/
namespace Universality.Boundary
open Binding.Derived Vectors

abbrev Stock := Nat × Nat
def join : Join Stock := fun h f w => w = (h.1 + f.1,h.2 + f.2)
abbrev either (h : Stock) := 0 < h.1 ∨ 0 < h.2
def check : Op join Unit where
  run h := if either h then some ((),h) else none
  localize := by
    intro h x k f w e z
    split at e
    · rename_i a
      cases e
      have b : either w := by
        unfold either at *
        rw [show w = _ from z]
        simp only
        omega
      exact ⟨w,by simp [b],z⟩
    · contradiction

theorem noMinimum :
    either = wp check (fun _ _ => True) ∧
    ¬ ∃ a, either a ∧ ∀ b, either b → a.1 ≤ b.1 ∧ a.2 ≤ b.2 := by
  constructor
  · funext h
    by_cases e : either h <;> simp [wp,check,e]
  · rintro ⟨a,ok,low⟩
    have p := (low (0,1) (.inr (by decide))).1
    have q := (low (1,0) (.inl (by decide))).2
    unfold either at ok
    simp only at p q
    omega

open Yuta.CopyDrop
open CompositionOrigin.Relation (sep)

def reusable (r : Bool) := ∀ n, (test r n 0 1).isSome = true

theorem independent (drop copy refund : Bool) :
    (Generated (copy = true) (drop = true) 1 0 ↔ drop = true) ∧
    (Generated (copy = true) (drop = true) 1 2 ↔ copy = true) ∧
    (reusable refund ↔ refund = true) := by
  refine ⟨by simp [exactGenerated],by simp [exactGenerated],?_⟩
  simp only [reusable,test,Option.isSome_map,succeeds]
  cases refund
  · exact ⟨fun p => by have := p 2; simp [need] at this,by intro h; cases h⟩
  · exact ⟨fun _ => rfl,fun _ _ => Nat.min_le_left ..⟩

-- Even the entire permission profile for repeated calls can agree
-- while the operation of contracting a reference differs.
theorem noClassifier :
    ¬ ∃ classify : (Nat → Nat → Nat → Option (List Bool × Nat)) → Prop,
      ∀ d c r, classify (test r) ↔ Generated (c = true) (d = true) 1 2 := by
  rintro ⟨f,h⟩
  have yes := (h false true true).mpr ((independent false true true).2.1.mpr rfl)
  have no := (independent false false true).2.1.mp ((h false false true).mp yes)
  cases no

-- One reusable unit cannot be split into two independently funded frames.
theorem shared :
    reusable true ∧ ¬ ∃ a b, a+b = 1 ∧ need true 1 ≤ a ∧ need true 1 ≤ b := by
  refine ⟨(independent false false true).2.2.mpr rfl,?_⟩
  simp [need]
  omega

def Copy (J : Join Nat) (P : Nat → Prop) := ∀ h, P h → sep J P P h
def overlay : Join Nat := fun h f w => w = max h f

theorem finiteCopy (n : Nat) : Copy plus (n ≤ ·) ↔ n = 0 := by
  constructor
  · intro c
    obtain ⟨a,b,j,p,q⟩ := c n (Nat.le_refl _)
    unfold plus at j
    omega
  · rintro rfl h p
    exact ⟨h,0,rfl,p,Nat.le_refl _⟩

-- Exactly the same successful runs and failures, even at zero.
-- Both resource structures support locality for a returned permit.
def over : Op overlay Unit where
  run := (emit true ()).run
  localize := by
    intro h x k f w e z
    change w = max h f at z
    subst w
    simp only [emit,ite_true] at e ⊢
    split at e
    · contradiction
    · cases e
      exact ⟨_,ite_eq_right (by omega),rfl⟩

theorem differentCopy :
    over.run = (emit true ()).run ∧
    (∀ h, wp over (fun _ _ => True) h ↔ 1 ≤ h) ∧
    Copy overlay (1 ≤ ·) ∧ ¬ Copy plus (1 ≤ ·) := by
  refine ⟨rfl,?_,fun h p => ⟨h,h,(Nat.max_self h).symm,p,p⟩,by simp [finiteCopy]⟩
  intro h
  cases h <;> simp [wp,over,emit]
end Universality.Boundary
