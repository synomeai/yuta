import research.Universality.Vectors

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

def covers (a b : Stock) := a.1 ≤ b.1 ∧ a.2 ≤ b.2

theorem noMinimum :
    Weakest (wp check (fun _ _ => True)) either ∧
    ¬ ∃ a, either a ∧ ∀ b, either b → covers a b := by
  constructor
  · apply (weakestIff ..).mpr
    funext h
    by_cases e : either h <;> simp [wp,check,e]
  · rintro ⟨a,ok,low⟩
    have p := (low (0,1) (.inr (by decide))).1
    have q := (low (1,0) (.inl (by decide))).2
    unfold either at ok
    simp only at p q
    omega

-- Identity, serial and parallel composition of wirings.
structure Wiring where
  ok : Nat → Nat → Prop
  same : ∀ n, ok n n
  seq : ∀ i j k, ok i j → ok j k → ok i k
  par : ∀ i j k l, ok i j → ok k l → ok (i+k) (j+l)

def wiring (drop copy : Bool) : Wiring where
  ok i j := (drop = true ∨ i ≤ j) ∧ (copy = true ∨ j ≤ i) ∧ (i = 0 → j = 0)
  same _ := ⟨.inr (by omega),.inr (by omega),id⟩
  seq := by intros; grind
  par := by intros; grind

def reusable (r : Bool) := ∀ n, (test r n 0 1).isSome = true

theorem independent (drop copy refund : Bool) :
    ((wiring drop copy).ok 1 0 ↔ drop = true) ∧
    ((wiring drop copy).ok 1 2 ↔ copy = true) ∧
    (reusable refund ↔ refund = true) := by
  refine ⟨by simp [wiring],by simp [wiring],?_⟩
  simp only [reusable,test,Option.isSome_map,succeeds]
  cases refund
  · exact ⟨fun p => by have := p 2; simp [need] at this,by intro h; cases h⟩
  · exact ⟨fun _ => rfl,fun _ _ => Nat.min_le_left ..⟩

-- Even the entire permission profile for repeated calls can agree
-- while the operation of contracting a reference differs.
theorem noClassifier :
    ¬ ∃ classify : (Nat → Nat → Nat → Option (List Bool × Nat)) → Prop,
      ∀ d c r, classify (test r) ↔ (wiring d c).ok 1 2 := by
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

/-- If a client must run safely beside every admissible neighbour,
its most permissive contract is determined by the spatial join. -/
def split {H : Type} (J : Join H) (P Q : H → Prop) (w : H) :=
  ∃ h f, J h f w ∧ P h ∧ Q f
def residual {H : Type} (J : Join H) (Q R : H → Prop) (h : H) :=
  ∀ f w, J h f w → Q f → R w

def spatial {H : Type} (J : Join H) (Q R : H → Prop) :
    Universal (fun W : H → Prop => ∀ P : H → Prop,
      (∀ w, split J P Q w → R w) ↔ ∀ h, P h → W h) := by
  have a (P : H → Prop) :
      (∀ w, split J P Q w → R w) ↔ ∀ h, P h → residual J Q R h := by
    constructor
    · exact fun e h p f w j q => e w ⟨h,f,j,p,q⟩
    · rintro e w ⟨h,f,j,p,q⟩
      exact e h p f w j q
  refine ⟨residual J Q R,a,?_⟩
  intro W b
  exact (weakestIff ..).mp (fun P => (a P).symm.trans (b P))

def Copy (J : Join Nat) (P : Nat → Prop) := ∀ h, P h → split J P P h
def overlay : Join Nat := fun h f w => w = max h f
def stock (n : Nat) (h : Nat) := n ≤ h

theorem finiteCopy (n : Nat) : Copy plus (stock n) ↔ n = 0 := by
  constructor
  · intro c
    obtain ⟨a,b,j,p,q⟩ := c n (Nat.le_refl _)
    unfold plus at j
    unfold stock at p q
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
    (∀ h, wp over (fun _ _ => True) h ↔ stock 1 h) ∧
    Copy overlay (stock 1) ∧ ¬ Copy plus (stock 1) := by
  refine ⟨rfl,?_,fun h p => ⟨h,h,(Nat.max_self h).symm,p,p⟩,by simp [finiteCopy]⟩
  intro h
  cases h <;> simp [wp,over,emit,stock]
end Universality.Boundary
