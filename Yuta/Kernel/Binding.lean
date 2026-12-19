import Yuta.Kernel.Expr

namespace Yuta.Expr

abbrev Ren := Nat → Nat
abbrev Sub := Nat → Expr

/-- Cross a binder without renaming its local variable. -/
def upRen (ρ : Ren) : Ren
  | 0 => 0
  | i+1 => ρ i + 1

def rename (ρ : Ren) : Expr → Expr
  | .sort u => .sort u
  | .const c => .const c
  | .var i => .var (ρ i)
  | .pi k b a t => .pi k b (rename ρ a) (rename (upRen ρ) t)
  | .lam b a t => .lam b (rename ρ a) (rename (upRen ρ) t)
  | .app f x => .app (rename ρ f) (rename ρ x)
  | .sigma b d a t => .sigma b d (rename ρ a) (rename (upRen ρ) t)
  | .pair a x y => .pair (rename ρ a) (rename ρ x) (rename ρ y)
  | .unpack x t => .unpack (rename ρ x) (rename (upRen (upRen ρ)) t)
  | .letE b x t => .letE b (rename ρ x) (rename (upRen ρ) t)

/-- Substitution images live outside the new binder. Shift their free variables. -/
def upSub (σ : Sub) : Sub
  | 0 => .var 0
  | i+1 => rename Nat.succ (σ i)

def subst (σ : Sub) : Expr → Expr
  | .sort u => .sort u
  | .const c => .const c
  | .var i => σ i
  | .pi k b a t => .pi k b (subst σ a) (subst (upSub σ) t)
  | .lam b a t => .lam b (subst σ a) (subst (upSub σ) t)
  | .app f x => .app (subst σ f) (subst σ x)
  | .sigma b d a t => .sigma b d (subst σ a) (subst (upSub σ) t)
  | .pair a x y => .pair (subst σ a) (subst σ x) (subst σ y)
  | .unpack x t => .unpack (subst σ x) (subst (upSub (upSub σ)) t)
  | .letE b x t => .letE b (subst σ x) (subst (upSub σ) t)

def single (a : Expr) : Sub
  | 0 => a
  | i+1 => .var i

/-- Discharge the innermost binder. This operation alone does not authorize
    beta reduction of an arbitrary computation. -/
def instantiate (body a : Expr) : Expr := subst (single a) body

private theorem upRen_id : upRen id = id := by
  funext i
  cases i <;> rfl

private theorem upSub_var : upSub var = var := by
  funext i
  cases i <;> rfl

@[simp] theorem rename_id (e : Expr) : rename id e = e := by
  induction e <;> simp [rename, upRen_id, *]

@[simp] theorem subst_id (e : Expr) : subst var e = e := by
  induction e <;> simp [subst, upSub_var, *]

private theorem upRen_comp (ρ τ : Ren) :
    upRen (ρ ∘ τ) = upRen ρ ∘ upRen τ := by
  funext i
  cases i <;> rfl

theorem rename_rename (ρ τ : Ren) (e : Expr) :
    rename ρ (rename τ e) = rename (ρ ∘ τ) e := by
  induction e generalizing ρ τ <;> simp [rename, upRen_comp, *]

private theorem upSub_ren (σ : Sub) (ρ : Ren) :
    upSub (σ ∘ ρ) = upSub σ ∘ upRen ρ := by
  funext i
  cases i <;> rfl

theorem subst_rename (σ : Sub) (ρ : Ren) (e : Expr) :
    subst σ (rename ρ e) = subst (σ ∘ ρ) e := by
  induction e generalizing σ ρ <;> simp [subst, rename, upSub_ren, *]

private theorem upRen_sub (ρ : Ren) (σ : Sub) :
    upSub (rename ρ ∘ σ) = rename (upRen ρ) ∘ upSub σ := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [upSub, Function.comp_apply, rename_rename]
    rfl

theorem rename_subst (ρ : Ren) (σ : Sub) (e : Expr) :
    rename ρ (subst σ e) = subst (rename ρ ∘ σ) e := by
  induction e generalizing ρ σ <;> simp [subst, rename, upRen_sub, *]

private theorem upSub_comp (σ τ : Sub) :
    upSub (subst σ ∘ τ) = subst (upSub σ) ∘ upSub τ := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [upSub, Function.comp_apply, rename_subst, subst_rename]
    rfl

theorem subst_subst (σ τ : Sub) (e : Expr) :
    subst σ (subst τ e) = subst (subst σ ∘ τ) e := by
  induction e generalizing σ τ <;> simp [subst, upSub_comp, *]

@[simp] theorem instantiate_shift (e a : Expr) :
    instantiate (rename Nat.succ e) a = e := by
  unfold instantiate
  rw [subst_rename]
  exact subst_id e

theorem subst_instantiate (σ : Sub) (body a : Expr) :
    subst σ (instantiate body a) =
      instantiate (subst (upSub σ) body) (subst σ a) := by
  unfold instantiate
  rw [subst_subst, subst_subst]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (instantiate_shift (σ i) (subst σ a)).symm

end Yuta.Expr
