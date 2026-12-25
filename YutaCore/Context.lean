import YutaCore.Substitution

/-! Scoped telescopes from Zero. Formation of their types is a separate judgment. -/
namespace YutaCore
open YutaUsage

abbrev Env (n : Nat) := Fin n → Mode
def extendEnv (b : Mode) (g : Env n) : Env (n+1) := Fin.cases b g

-- Each declaration can mention exactly the preceding slots.
inductive Ctx : Nat → Type where
  | nil : Ctx 0
  | bind (Γ : Ctx n) (b : Mode) (A : Term n) : Ctx (n+1)

variable {n m p : Nat} {Γ : Ctx n} {Δ : Ctx m} {Θ : Ctx p}

def modes : {n : Nat} → Ctx n → Env n
  | _, .nil => Fin.elim0
  | _, .bind g b _ => extendEnv b (modes g)

-- Results live in the entire context, including the declaration itself.
-- Runtime lookup follows just the chosen predecessor. Keep the original
-- declarative equations for reduction, proofs and checker correctness.
private def modeAt : {n : Nat} → Ctx n → Fin n → Mode
  | _, .nil, i => Fin.elim0 i
  | _, .bind g b _, i =>
    if h : i.val = 0 then b else modeAt g ⟨i.val-1,by omega⟩

@[csimp] private theorem modeAt_eq : @modes = @modeAt := by
  funext n g
  induction g with
  | nil => funext i; exact Fin.elim0 i
  | bind g b a ih =>
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrFun ih i

def lookup : {n : Nat} → Ctx n → Fin n → Term n
  | _, .nil => Fin.elim0
  | _, .bind g _ a => Fin.cases (wk a) (wk ∘ lookup g)

private def lookupFast : {n : Nat} → Ctx n → Fin n → Term n
  | _, .nil => Fin.elim0
  | _, .bind g _ a => fun i =>
    -- Delay weakening until the selected branch is known.
    Fin.cases (fun _ : Unit => wk a) (fun j _ => wk (lookupFast g j)) i ()

@[csimp] private theorem lookupFast_eq : @lookup = @lookupFast := by
  funext n g i
  induction g with
  | nil => exact Fin.elim0 i
  | bind g b a ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg wk (ih j)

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

end YutaCore
