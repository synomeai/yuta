import Yuta.Kernel.Binding

namespace Yuta.Expr

/-- Only local scope is checked. A constant may still be undeclared.
    Scope is independent of phase, usage and typing. -/
def inScope (n : Nat) : Expr → Bool
  | .sort _ | .const _ => true
  | .var i => i < n
  | .pi _ _ a t | .sigma _ _ a t | .lam _ a t | .letE _ a t =>
    inScope n a && inScope (n+1) t
  | .pair a x y => inScope n a && inScope n x && inScope n y
  | .unpack x t => inScope n x && inScope (n+2) t
  | .app f x => inScope n f && inScope n x

def RenFits (n m : Nat) (ρ : Ren) := ∀ i, i < n → ρ i < m

def SubFits (n m : Nat) (σ : Sub) := ∀ i, i < n → inScope m (σ i) = true

theorem RenFits.up {n m : Nat} {ρ : Ren} (h : RenFits n m ρ) :
    RenFits (n+1) (m+1) (upRen ρ) := by
  intro i hi
  cases i with
  | zero => exact Nat.zero_lt_succ _
  | succ i => exact Nat.succ_lt_succ (h i (Nat.lt_of_succ_lt_succ hi))

theorem inScope_rename {n m : Nat} {ρ : Ren} {e : Expr}
    (he : inScope n e = true) (h : RenFits n m ρ) :
    inScope m (rename ρ e) = true := by
  induction e generalizing n m ρ with
  | var i => exact decide_eq_true (h i (of_decide_eq_true he))
  | sort | const => rfl
  | pi _ _ _ _ ha ht | sigma _ _ _ _ ha ht | lam _ _ _ ha ht | letE _ _ _ ha ht =>
    simp only [inScope, rename, Bool.and_eq_true] at *
    exact ⟨ha he.1 h, ht he.2 h.up⟩
  | pair _ _ _ ha hx hy =>
    simp only [inScope, rename, Bool.and_eq_true] at *
    exact ⟨⟨ha he.1.1 h, hx he.1.2 h⟩, hy he.2 h⟩
  | unpack _ _ hx ht =>
    simp only [inScope, rename, Bool.and_eq_true] at *
    exact ⟨hx he.1 h, ht he.2 h.up.up⟩
  | app _ _ hf hx =>
    simp only [inScope, rename, Bool.and_eq_true] at *
    exact ⟨hf he.1 h, hx he.2 h⟩

theorem SubFits.up {n m : Nat} {σ : Sub} (h : SubFits n m σ) :
    SubFits (n+1) (m+1) (upSub σ) := by
  intro i hi
  cases i with
  | zero => simp [inScope, upSub]
  | succ i =>
    exact inScope_rename (h i (Nat.lt_of_succ_lt_succ hi))
      (ρ := Nat.succ) (fun _ hj => Nat.succ_lt_succ hj)

theorem inScope_subst {n m : Nat} {σ : Sub} {e : Expr}
    (he : inScope n e = true) (h : SubFits n m σ) :
    inScope m (subst σ e) = true := by
  induction e generalizing n m σ with
  | var i => exact h i (of_decide_eq_true he)
  | sort | const => rfl
  | pi _ _ _ _ ha ht | sigma _ _ _ _ ha ht | lam _ _ _ ha ht | letE _ _ _ ha ht =>
    simp only [inScope, subst, Bool.and_eq_true] at *
    exact ⟨ha he.1 h, ht he.2 h.up⟩
  | pair _ _ _ ha hx hy =>
    simp only [inScope, subst, Bool.and_eq_true] at *
    exact ⟨⟨ha he.1.1 h, hx he.1.2 h⟩, hy he.2 h⟩
  | unpack _ _ hx ht =>
    simp only [inScope, subst, Bool.and_eq_true] at *
    exact ⟨hx he.1 h, ht he.2 h.up.up⟩
  | app _ _ hf hx =>
    simp only [inScope, subst, Bool.and_eq_true] at *
    exact ⟨hf he.1 h, hx he.2 h⟩

theorem inScope_instantiate {n : Nat} {t a : Expr}
    (ht : inScope (n+1) t = true) (ha : inScope n a = true) :
    inScope n (instantiate t a) = true := by
  apply inScope_subst ht
  intro i hi
  cases i with
  | zero => exact ha
  | succ i => exact decide_eq_true (Nat.lt_of_succ_lt_succ hi)

end Yuta.Expr
