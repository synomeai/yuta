import K2.Flow

/-! Partial compilation into a scope-indexed, untyped lambda calculus.
    Type-only nodes in retained positions fail closed. -/
namespace Yuta.K2.Conv
open K1 Mixed

inductive Code : Nat → Type where
  | var (i : Fin n) : Code n
  | lam (t : Code (n+1)) : Code n
  | app (f x : Code n) : Code n
  deriving DecidableEq

variable {n m : Nat}
abbrev Layout (n m : Nat) := Fin n → Option (Fin m)
def keep (ρ : Layout n m) : Layout (n+1) (m+1) :=
  Fin.cases (some 0) (fun i => (ρ i).map Fin.succ)
def drop (ρ : Layout n m) : Layout (n+1) m := Fin.cases none ρ

def width : {n : Nat} → Ctx n → Nat
  | _, .nil => 0
  | _, .bind g b _ => if live b then width g + 1 else width g

def layout : {n : Nat} → (g : Ctx n) → Layout n (width g)
  | _, .nil => Fin.elim0
  | _, .bind g .linear _ | _, .bind g .reuse _ => keep (layout g)
  | _, .bind g .erased _ | _, .bind g .ghostReuse _ => drop (layout g)

def emit {n m : Nat} (ρ : Layout n m) : Plan n → Option (Code m)
  | .typeOnly => none
  | .var i => (ρ i).map Code.var
  | .bind true t => (emit (keep ρ) t).map Code.lam
  | .bind false t => emit (drop ρ) t
  | .app f x => return .app (← emit ρ f) (← emit ρ x)

variable {Γ : Ctx n} {t : Term n} {d : Demand n} {p : Plan n}

private theorem addZero (a b : Q) (e : a + b = 0) : a = 0 ∧ b = 0 := by
  cases a <;> cases b <;> first | decide | contradiction

private theorem mulLive (b : Mode) (x : Q) (h : live b = true)
    (e : (hi b).get 1 * x = 0) : x = 0 := by
  cases b <;> cases x <;> first | rfl | contradiction

-- Agreement on used runtime slots suffices, even under nested binders.
theorem Flow.agree (h : Flow Γ t d p) (ρ τ : Layout n m)
    (same : ∀ i, (d i).get 1 ≠ 0 → ρ i = τ i) : emit ρ p = emit τ p := by
  induction h generalizing m with
  | univ | pi => rfl
  | var i =>
    have e := same i (by simp only [basis,ite_true]; exact (show (1 : Q) ≠ 0 by decide))
    simp [emit,e]
  | @lam _ _ b _ _ _ _ _ _ _ _ ih =>
    cases e : live b with
    | true =>
      simp only [emit]
      apply congrArg (Option.map Code.lam)
      apply ih
      intro i
      cases i using Fin.cases with
      | zero => exact fun _ => rfl
      | succ j => exact fun ne => congrArg (Option.map Fin.succ) (same j ne)
    | false =>
      simp only [emit]
      apply ih
      intro i
      cases i using Fin.cases with
      | zero => exact fun _ => rfl
      | succ j => exact same j
  | @app _ _ _ _ _ b _ _ u _ _ v _ _ _ _ _ l r =>
    have z (i : Fin _) (e : (combine b u v i).get 1 = 0) :=
      addZero ((u i).get 1) ((hi b).get 1 * (v i).get 1) e
    have left := l ρ τ (fun i ne => same i fun e => ne (z i e).1)
    unfold applyPlan
    split
    · rename_i hb
      have right := r ρ τ (fun i ne => same i fun e => ne (mulLive b _ hb (z i e).2))
      simp only [emit,left,right]
    · exact left

theorem Accepted.noninterference {A : Term n} (h : Accepted Γ t A p) (ρ τ : Layout n m)
    (same : ∀ i, live (modes Γ i) = true → ρ i = τ i) : emit ρ p = emit τ p := by
  obtain ⟨d,flow,_,upper⟩ := h.use
  apply flow.agree
  intro i ne
  apply same
  have bound := upper i 1
  simp only [Function.comp_apply] at bound
  generalize modes Γ i = b at *
  cases b <;> first | rfl | skip
  all_goals
    have z := Nat.eq_zero_of_le_zero (show _ ≤ 0 from bound)
    revert ne
    generalize (d i).get 1 = x at *
    cases x <;> first | contradiction | exact fun h => (h rfl).elim

def compile (fuel : Nat) (Γ : Ctx n) (t : Term n) : Option (Code (width Γ)) := do
  let (_,p) ← check fuel Γ t
  emit (layout Γ) p

theorem compileSound (e : compile fuel Γ t = some c) :
    ∃ A p, Accepted Γ t A p ∧ emit (layout Γ) p = some c := by
  unfold compile at e
  cases h : check fuel Γ t with
  | none => simp [h] at e
  | some pair =>
    obtain ⟨a,q⟩ := pair
    exact ⟨_,_,checkSound h,by simpa [h] using e⟩

theorem layout_live (Γ : Ctx n) (i : Fin n) :
    (layout Γ i).isSome = live (modes Γ i) := by
  induction Γ with
  | nil => exact Fin.elim0 i
  | bind g b a ih =>
    cases i using Fin.cases with
    | zero => cases b <;> rfl
    | succ j =>
      cases b <;> simp [layout,keep,drop,modes,extendEnv] <;> first | exact ih j | rw [← ih j]; cases layout g j <;> rfl

-- A successful erased application emits the function's exact skeleton.
-- The function alone need not discharge the argument's linear obligations.
theorem erasedApp {f x : Term n} {fuel : Nat} {F : Term n}
    (hf : infer fuel Γ f = some F) (head : reduce fuel F = .pi k b A B)
    (gone : live b = false) (ok : compile fuel Γ (.app f x) = some c) :
    ∃ v p, scan fuel Γ f = some (v,p) ∧ emit (layout Γ) p = some c := by
  unfold compile at ok
  cases hc : check fuel Γ (.app f x) with
  | none => simp [hc] at ok
  | some z =>
    obtain ⟨a,p⟩ := z
    have em : emit (layout Γ) p = some c := by simpa [hc] using ok
    unfold check at hc
    rw [scan,hf] at hc
    cases H : scan fuel Γ f <;> cases X : scan fuel Γ x <;>
      simp [H,X,head,applyPlan,gone,guard] at hc
    all_goals
      cases hi : infer fuel Γ (.app f x) <;> simp [hi] at hc
      split at hc <;> try contradiction
      simp at hc
      split at hc <;> try contradiction
      cases hc
      exact ⟨_,_,rfl,em⟩


theorem erasedArgument {f x y : Term n} {fuel : Nat} {F : Term n}
    (hf : infer fuel Γ f = some F) (head : reduce fuel F = .pi k b A B)
    (gone : live b = false) (left : compile fuel Γ (.app f x) = some c)
    (right : compile fuel Γ (.app f y) = some out) : c = out := by
  obtain ⟨_,_,h,l⟩ := erasedApp hf head gone left
  obtain ⟨_,_,g,r⟩ := erasedApp hf head gone right
  rw [h] at g
  cases g
  exact Option.some.inj (l.symm.trans r)

end Yuta.K2.Conv
