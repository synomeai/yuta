import K7.Binding

namespace Yuta.K7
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

-- Fin.cases uses induction. In a strict executable it can evaluate earlier
-- indices recursively even though only the immediate predecessor is needed.
def slot {α : Type} (z : α) (s : Fin n → α) : Fin (n+1) → α
  | ⟨0,_⟩ => z
  | ⟨i+1,h⟩ => s ⟨i,Nat.lt_of_succ_lt_succ h⟩

def directModes : {n : Nat} → Ctx n → Env n
  | _, .nil => Fin.elim0
  | _, .bind g b _ => slot b (directModes g)

def directLookup : {n : Nat} → Ctx n → Fin n → Term n
  | _, .nil => Fin.elim0
  | _, .bind g _ a => slot (wk a) (wk ∘ directLookup g)

@[csimp] theorem modes_direct : @modes = @directModes := by
  funext n g
  induction g with
  | nil => rfl
  | bind g b a ih =>
    rw [modes,directModes,ih]
    funext i; cases i using Fin.cases <;> rfl

@[csimp] theorem lookup_direct : @lookup = @directLookup := by
  funext n g
  induction g with
  | nil => rfl
  | bind g b a ih =>
    rw [lookup,directLookup,ih]
    funext i; cases i using Fin.cases <;> rfl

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

theorem ren_expose (ρ : Ren n m) (S : Term n) (M : Term (n+1)) :
    ren (up (up ρ)) (expose S M) = expose (ren ρ S) (ren (up ρ) M) := by
  unfold expose; rw [ren_sub,sub_ren]
  apply congrArg (fun s => sub s M)
  funext i
  cases i using Fin.cases with
  | zero =>
    change Term.pack (ren (up (up ρ)) (wk (wk S))) (.var 1) (.var 0) = _
    rw [ren_wk,ren_wk]; rfl
  | succ => rfl

end Yuta.K7
