import YutaCore.Matrix

namespace YutaCore.Plan
open YutaUsage

abbrev Images (n m : Nat) := Fin n → Plan m
variable {n m k : Nat}

def rename {n m : Nat} (ρ : Ren n m) : Plan n → Plan m
  | .missing => .missing
  | .var i => .var (ρ i)
  | .lam b t => .lam b (rename (up ρ) t)
  | .app b f x => .app b (rename ρ f) (rename ρ x)
  | .pack b c x y => .pack b c (rename ρ x) (rename ρ y)
  | .split b c x t => .split b c (rename ρ x) (rename (up (up ρ)) t)

def raise (s : Images n m) : Images (n+1) (m+1) :=
  Fin.cases (.var 0) (fun i => rename Fin.succ (s i))

def replace {n m : Nat} (s : Images n m) : Plan n → Plan m
  | .missing => .missing
  | .var i => s i
  | .lam b t => .lam b (replace (raise s) t)
  | .app b f x => .app b (replace s f) (replace s x)
  | .pack b c x y => .pack b c (replace s x) (replace s y)
  | .split b c x t => .split b c (replace s x) (replace (raise (raise s)) t)

@[simp] theorem rename_id (p : Plan n) : rename id p = p := by
  induction p <;> simp [rename,up_id, *]

theorem rename_comp (θ : Ren m k) (ρ : Ren n m) (p : Plan n) :
    rename θ (rename ρ p) = rename (θ ∘ ρ) p := by
  induction p generalizing m k <;> simp [rename,up_comp, *]

theorem replace_rename (s : Images m k) (ρ : Ren n m) (p : Plan n) :
    replace s (rename ρ p) = replace (s ∘ ρ) p := by
  have l {a b c} (t : Images b c) (r : Ren a b) : raise t ∘ up r = raise (t ∘ r) := by
    funext i; cases i using Fin.cases <;> rfl
  induction p generalizing m k <;> simp [rename,replace, *]

theorem rename_replace (θ : Ren m k) (s : Images n m) (p : Plan n) :
    rename θ (replace s p) = replace (rename θ ∘ s) p := by
  have l {a b c} (r : Ren b c) (t : Images a b) :
      rename (up r) ∘ raise t = raise (rename r ∘ t) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change rename (up r) (rename Fin.succ (t j)) = rename Fin.succ (rename r (t j))
      rw [rename_comp,rename_comp]; rfl
  induction p generalizing m k <;> simp [rename,replace, *]

theorem replace_comp (t : Images m k) (s : Images n m) (p : Plan n) :
    replace t (replace s p) = replace (replace t ∘ s) p := by
  have l {a b c} (x : Images b c) (y : Images a b) :
      replace (raise x) ∘ raise y = raise (replace x ∘ y) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change replace (raise x) (rename Fin.succ (y j)) = rename Fin.succ (replace x (y j))
      rw [replace_rename,rename_replace]; rfl
  induction p generalizing m k <;> simp [replace, *]

@[simp] theorem replace_id (p : Plan n) : replace Plan.var p = p := by
  have l {a} : raise (Plan.var : Images a a) = Plan.var := by
    funext i; cases i using Fin.cases <;> rfl
  induction p <;> simp [replace, *]

theorem varRename (ρ : Ren n m) (p : Plan n) :
    replace (Plan.var ∘ ρ) p = rename ρ p := by rw [← replace_rename, replace_id]

def columns (s : Images n m) : Mat D m n := fun i j => (s j).demand i

private theorem empty (M : Mat D m n) : act M (fun _ => 0) = fun _ => 0 := by
  funext i
  simp only [act,Rig.mc _ (0 : D),Rig.zm,totalZero]

private theorem renLift {M : Mat D m n} {ρ : Ren n m}
    (h : ∀ j, (fun i => M i j) = basis (ρ j)) :
    ∀ j, (fun i => lift M i j) = basis (up ρ j) := by
  intro j; funext i
  cases j using Fin.cases with
  | zero => cases i using Fin.cases <;> rfl
  | succ j =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simpa [basis,lift,up] using congrFun (h j) i

theorem renameDemand {M : Mat D m n} {ρ : Ren n m} (p : Plan n)
    (h : ∀ j, (fun i => M i j) = basis (ρ j)) :
    (rename ρ p).demand = act M p.demand := by
  induction p generalizing m with
  | missing => exact (empty M).symm
  | var j => exact ((act_basis M j).trans (h j)).symm
  | lam b p ih =>
    funext i
    exact (congrFun (ih (renLift h)) i.succ).trans (tailAct _ i)
  | app b p q l r =>
    rw [show (app b p q).demand = (fun i => p.demand i + b.weight * q.demand i) from rfl,
        act_add,act_scale]
    funext i; simp only [rename,demand,l h,r h]
  | pack b c p q l r =>
    rw [show (pack b c p q).demand = (fun i => b.weight * p.demand i + c.weight * q.demand i) from rfl,
        act_add,act_scale,act_scale]
    funext i; simp only [rename,demand,l h,r h]
  | split b c p q l r =>
    rw [show (split b c p q).demand = (fun i => p.demand i + q.demand i.succ.succ) from rfl,act_add]
    funext i
    simp only [rename,demand,l h,r (renLift (renLift h)),tailAct]

theorem columns_raise (s : Images n m) : columns (raise s) = lift (columns s) := by
  funext i j
  cases j using Fin.cases with
  | zero => cases i using Fin.cases <;> rfl
  | succ j =>
    let N : Mat D (m+1) m := Fin.cases (fun _ => 0) eye
    have e : ∀ j, (fun i => N i j) = basis j.succ := by
      intro k; funext l; cases l using Fin.cases <;> simp [N,eye,basis,Ne.symm (Fin.succ_ne_zero k)]
    change (rename Fin.succ (s j)).demand i = _
    rw [renameDemand _ e]
    cases i using Fin.cases with
    | zero => simp [N,act,Rig.zm,totalZero,lift,basis,Fin.succ_ne_zero]
    | succ k => exact congrFun (identity (s j).demand) k

/-- Exact even before any typing or resource assumptions. -/
theorem replaceDemand (s : Images n m) (p : Plan n) :
    (replace s p).demand = act (columns s) p.demand := by
  induction p generalizing m with
  | missing => exact (empty _).symm
  | var j => exact (act_basis (columns s) j).symm
  | lam b p ih =>
    funext i
    simp only [replace,demand,ih,columns_raise,tailAct]
  | app b p q l r =>
    rw [show (app b p q).demand = (fun i => p.demand i + b.weight * q.demand i) from rfl,
        act_add,act_scale]
    funext i; simp only [replace,demand,l,r]
  | pack b c p q l r =>
    rw [show (pack b c p q).demand = (fun i => b.weight * p.demand i + c.weight * q.demand i) from rfl,
        act_add,act_scale,act_scale]
    funext i; simp only [replace,demand,l,r]
  | split b c p q l r =>
    rw [show (split b c p q).demand = (fun i => p.demand i + q.demand i.succ.succ) from rfl,act_add]
    funext i
    simp only [replace,demand,l,r,columns_raise,tailAct]

theorem columns_comp (t : Images m k) (s : Images n m) :
    columns (replace t ∘ s) = mul (columns t) (columns s) := by
  funext i j
  exact congrFun (replaceDemand t (s j)) i

end YutaCore.Plan
