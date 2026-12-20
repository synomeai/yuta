import research.Dependency
import K2.Budget

namespace Yuta.Mixed
open K1 K1b
variable {n m p : Nat} {G : Env n} {H : Env m}

structure Checks (G : Env n) (f : Ix 1) (t : T n) (A : Ty n) : Prop where
  valid : Valid t
  indexEq : index A = eval f (desc t)
  use : OK G (usage t)

theorem Checks.subst {f : Ix 1} {t : T n} {A : Ty n} {σ : Fin n → T m}
    (h : Checks G f t A) (v : ∀ i, Valid (σ i)) (s : Maps G H (columns σ)) :
    Checks H f (sub σ t) (reindex (fun i => desc (σ i)) A) := by
  refine ⟨valid_sub h.valid v,?_,?_⟩
  · rw [natural,h.indexEq,desc_sub]; exact inst_inst _ (fun _ => desc t) f
  · rw [usage_sub]; exact s _ h.use

theorem Checks.noninterference {f : Ix 1} {t : T n} {A : Ty n}
    (h : Checks G f t A) (σ τ : Fin n → T m)
    (agree : ∀ i, G i = .linear ∨ G i = .reuse → project 1 (σ i) = project 1 (τ i)) :
    project 1 (sub σ t) = project 1 (sub τ t) := by
  apply project_agree
  intro i ne
  apply agree
  have bound := h.use.2 i 1
  have nz : rank ((usage t i).get 1) ≠ 0 := by
    generalize (usage t i).get 1 = x at *
    cases x <;> first | contradiction | decide
  simp only [Function.comp_apply] at bound
  cases e : G i <;> rw [e] at bound
  · exact .inl rfl
  · exact False.elim (nz (Nat.eq_zero_of_le_zero bound))
  · exact .inr rfl
  · exact False.elim (nz (Nat.eq_zero_of_le_zero bound))

def shift (i : Fin n) : T (n+1) := .var i.succ
def under (σ : Fin n → T m) : Fin (n+1) → T (m+1) :=
  Fin.cases (.var 0) (fun i => sub shift (σ i))

theorem under_columns (σ : Fin n → T m) :
    columns (under σ) = lift (columns σ) := by
  funext i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      change usage (sub shift (σ j)) 0 = 0
      rw [usage_sub]
      simp only [act,columns,shift,usage,basis,Ne.symm (Fin.succ_ne_zero _),ite_false,
        Rig.zm,totalZero]
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      change basis (0 : Fin (m+1)) i.succ = (0 : D)
      simp [basis,Fin.succ_ne_zero]
    | succ j =>
      change usage (sub shift (σ j)) i.succ = usage (σ j) i
      rw [usage_sub]
      simp only [act,columns,shift,usage,basis,Fin.succ_inj]
      simp only [eq_comm (a := i)]
      exact select _ i

-- A single successful instantiation need not validate a reusable image.
def onceEnv : Env 1 := fun _ => .linear
def manyEnv : Env 1 := fun _ => .reuse
example : OK manyEnv (usage Tests.x) ∧ OK onceEnv (usage Tests.x) ∧
    ¬ Maps manyEnv onceEnv eye := by
  refine ⟨?_,?_,?_⟩
  · constructor <;> intro i c <;> have : i = 0 := by omega
    all_goals subst i; rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> decide
  · constructor <;> intro i c <;> have : i = 0 := by omega
    all_goals subst i; rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> decide
  · intro h
    have bad := ((endpoints _).mp h).1 0 0
    rw [identity] at bad
    contradiction

-- A positive mixed substitution: contraction of the two reusable slots.
def mixed : Env 2 := Fin.cases .erased (fun _ => .reuse)
def source : Env 3 := Fin.cases .erased (fun _ => .reuse)
def contract : Fin 3 → T 2 := Fin.cases (.var 0) (fun _ => .var 1)

theorem contractOK : Maps source mixed (columns contract) := by
  apply (endpoints _).mpr
  constructor <;> intro i c <;>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> decide

end Yuta.Mixed
