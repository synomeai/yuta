import Yuta.Kernel_HoleOrigin_Open
import Yuta.Kernel_Locality_Core

namespace HoleOrigin
open CoGeneration CoGeneration.Observation CompositionOrigin.Incidence
variable {I : Type} {S : Sig I} {X Y R : I → Type} {i : I}

theorem onBoundary (t : Part S X i) (P : ∀ j, X j → Prop) :
    (∀ j x, Uses t j x → P j x) ↔ ∀ u, P (label t u).1 (label t u).2 := by
  constructor
  · exact fun h u => h _ _ ⟨u,rfl⟩
  · rintro h j x ⟨u,e⟩
    exact (congrArg (fun z : Sigma X => P z.1 z.2) e).mp (h u)

/-- With the original tree visible, no used name can be dropped
unless the available fillings themselves are indistinguishable. -/
theorem exact (t : Part S X i) (f g : ∀ i, X i → Tree S i) :
    finish S f i t = finish S g i t ↔ ∀ j x, Uses t j x → f j x = g j x := by
  induction t with
  | stop x =>
    constructor
    · intro h j y e
      have p := (stopUses x y).mp e
      cases p; exact h
    · exact fun h => h _ x ⟨(),rfl⟩
  | step a k ih =>
    change Tree.node a (fun p => finish S f _ (k p)) =
      Tree.node a (fun p => finish S g _ (k p)) ↔ _
    simp only [Tree.node.injEq,heq_eq_eq, true_and,funext_iff,ih,stepUses]
    constructor
    · rintro h j x ⟨p,e⟩; exact h p j x e
    · exact fun h p j x e => h j x ⟨p,e⟩

/-- A cut is sufficient precisely when it includes every varying used
name. Need an actual filling to rule out vacuous comparisons. -/
theorem minimum (t : Part S X i) (base : ∀ i, X i → Tree S i)
    (B : Sigma X → Prop) :
    (∀ f g : ∀ i, X i → Tree S i, (∀ j x, B ⟨j,x⟩ → f j x = g j x) →
      finish S f i t = finish S g i t) ↔
    ∀ j x, Uses t j x → (∃ u : Tree S j, u ≠ base j x) → B ⟨j,x⟩ := by
  classical
  constructor
  · rintro h j x hit ⟨u,ne⟩
    apply Classical.byContradiction; intro no
    let f : ∀ k, X k → Tree S k := fun k y =>
      if e : (⟨k,y⟩ : Sigma X) = ⟨j,x⟩ then cast (congrArg (fun z : Sigma X => Tree S z.1) e.symm) u else base k y
    have same := h f base (by
      intro k y b
      have d : (⟨k,y⟩ : Sigma X) ≠ ⟨j,x⟩ := fun e => no (e ▸ b)
      simp only [f,dite_eq_right d])
    have q := (exact t f base).mp same j x hit
    exact ne (by simpa [f] using q)
  · intro cover f g agree
    apply (exact t f g).mpr
    intro j x hit
    by_cases v : ∃ u : Tree S j, u ≠ base j x
    · exact agree j x (cover j x hit v)
    · have un (u : Tree S j) : u = base j x := Classical.byContradiction fun n => v ⟨u,n⟩
      exact (un _).trans (un _).symm

variable (L : Law S R)
abbrev Offers (X R : I → Type) := ∀ j, X j → R j → Prop

/-- Compute the exact residual contract before choosing any suppliers.
Each occurrence can demand a different resource annotation. -/
def residual (t : Part S X i) (A : Offers X R) : R i → Prop :=
  extend (A := fun j => R j → Prop) (S := S)
    (fun j a k r => ∃ u, L j a r u ∧ ∀ p, k p (u p)) A i t

theorem split (t : Part S X i) (f : ∀ i, X i → Tree S i) (r : R i) :
    holds L (finish S f i t) r ↔ residual L t (fun j x => holds L (f j x)) r := by
  induction t with
  | stop => rfl
  | step a k ih =>
    rw [show finish S f _ (.step a k) = .node a (fun p => finish S f _ (k p)) from rfl,
      localIff]
    simp only [ih]
    rfl

theorem nested (t : Part S X i) (f : ∀ j, X j → Part S Y j) (A : Offers Y R) :
    residual L (graft f i t) A = residual L t (fun j x => residual L (f j x) A) :=
  fusion (A := fun j => R j → Prop) (S := S)
    (fun j a k r => ∃ u, L j a r u ∧ ∀ p, k p (u p)) f A t

theorem locality (t : Part S X i) (f g : ∀ i, X i → Tree S i)
    (h : ∀ j x, Uses t j x → le (holds L) (f j x) (g j x)) :
    le (holds L) (finish S f i t) (finish S g i t) := by
  induction t with
  | stop x => exact h _ x ⟨(),rfl⟩
  | step a k ih =>
    exact node L a (fun p => finish S f _ (k p)) (fun p => finish S g _ (k p))
      (fun p => ih p fun j x e => h j x ((stepUses ..).mpr ⟨p,e⟩))

end HoleOrigin
