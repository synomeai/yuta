import K2.Binding

namespace Yuta.K2
open Mixed K1

-- Each declaration can mention exactly the preceding slots.
inductive Ctx : Nat → Type where
  | nil : Ctx 0
  | bind (Γ : Ctx n) (b : Mode) (A : Term n) : Ctx (n+1)

variable {n m p : Nat} {Γ : Ctx n} {Δ : Ctx m} {Θ : Ctx p}

def modes : {n : Nat} → Ctx n → Env n
  | _, .nil => Fin.elim0
  | _, .bind g b _ => extendEnv b (modes g)

-- Results live in the entire context, including the declaration itself.
def lookup : {n : Nat} → Ctx n → Fin n → Term n
  | _, .nil => Fin.elim0
  | _, .bind g _ a => Fin.cases (wk a) (wk ∘ lookup g)

structure Preserves (Γ : Ctx n) (Δ : Ctx m) (ρ : Ren n m) : Prop where
  mode : ∀ i, modes Δ (ρ i) = modes Γ i
  ty : ∀ i, lookup Δ (ρ i) = ren ρ (lookup Γ i)

theorem Preserves.id (Γ : Ctx n) : Preserves Γ Γ _root_.id :=
  ⟨fun _ => rfl,fun _ => (ren_id _).symm⟩

theorem Preserves.comp {ρ : Ren n m} {θ : Ren m p}
    (a : Preserves Γ Δ ρ) (b : Preserves Δ Θ θ) : Preserves Γ Θ (θ ∘ ρ) :=
  ⟨fun i => (b.mode _).trans (a.mode i),fun i => by
    simp only [Function.comp_apply,b.ty,a.ty,ren_ren]⟩

-- Weakening for lookup does not imply permission to drop a linear slot.
theorem weaken (Γ : Ctx n) (b : Mode) (A : Term n) :
    Preserves Γ (.bind Γ b A) Fin.succ := ⟨fun _ => rfl,fun _ => rfl⟩

theorem ren_wk (ρ : Ren n m) (a : Term n) :
    ren (up ρ) (wk a) = wk (ren ρ a) := by
  unfold wk; rw [ren_ren,ren_ren]; rfl

theorem Preserves.lifted {ρ : Ren n m} (a : Preserves Γ Δ ρ) (b : Mode) (A : Term n) :
    Preserves (.bind Γ b A) (.bind Δ b (ren ρ A)) (up ρ) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact a.mode i
  · intro i
    cases i using Fin.cases with
    | zero => exact (ren_wk ρ A).symm
    | succ i => exact (congrArg wk (a.ty i)).trans (ren_wk ρ _).symm

-- Each variable contributes one basis column. Unlike general substitution
-- this special case needs no typing derivation to determine the demand.
def matrix (ρ : Ren n m) : Mat D m n := fun i j => basis (ρ j) i

theorem matrix_up (ρ : Ren n m) : matrix (up ρ) = Mixed.lift (matrix ρ) := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [matrix,up,Mixed.lift,basis,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _)]

theorem matrix_comp (θ : Ren m p) (ρ : Ren n m) :
    matrix (θ ∘ ρ) = mul (matrix θ) (matrix ρ) := by
  funext i j
  exact (congrFun (act_basis (matrix θ) (ρ j)) i).symm

structure Admissible (Γ : Ctx n) (Δ : Ctx m) (ρ : Ren n m) : Prop extends Preserves Γ Δ ρ where
  safe : Maps (modes Γ) (modes Δ) (matrix ρ)

theorem Admissible.id (Γ : Ctx n) : Admissible Γ Γ _root_.id :=
  ⟨Preserves.id Γ,Mixed.unit _⟩

theorem Admissible.comp {ρ : Ren n m} {θ : Ren m p}
    (a : Admissible Γ Δ ρ) (b : Admissible Δ Θ θ) : Admissible Γ Θ (θ ∘ ρ) :=
  ⟨a.toPreserves.comp b.toPreserves,by rw [matrix_comp]; exact a.safe.comp b.safe⟩

theorem Admissible.lifted {ρ : Ren n m} (a : Admissible Γ Δ ρ) (b : Mode) (A : Term n) :
    Admissible (.bind Γ b A) (.bind Δ b (ren ρ A)) (up ρ) :=
  ⟨a.toPreserves.lifted b A,by rw [matrix_up]; exact a.safe.lifted b⟩

end Yuta.K2
