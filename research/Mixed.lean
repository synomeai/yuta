import research.Dependency

/-! K1c. Uniform substitution on mixed resource contexts. -/
namespace Yuta.Mixed
open K1 K1b

inductive Mode where
  | linear | erased | reuse | ghostReuse

abbrev Env (n : Nat) := Fin n → Mode
def lo : Mode → D
  | .linear => 1
  | .erased => ghost
  | _ => 0
def hi : Mode → D
  | .linear => 1
  | .erased => ghost
  | .reuse => pair .many .many (by decide)
  | .ghostReuse => pair .many 0 (by decide)

variable {n m p : Nat} {G : Env n} {H : Env m} {J : Env p}
abbrev Demand (n : Nat) := Vec D n
def Below (v w : Demand n) := ∀ i c, rank ((v i).get c) ≤ rank ((w i).get c)
def OK (G : Env n) (v : Demand n) := Below (lo ∘ G) v ∧ Below v (hi ∘ G)
def Maps (G : Env n) (H : Env m) (M : Mat D m n) :=
  ∀ v, OK G v → OK H (act M v)

theorem bounds (G : Env n) : Below (lo ∘ G) (hi ∘ G) := by
  intro i c
  simp only [Function.comp_apply]
  rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> cases G i <;> decide

theorem Below.trans {u v w : Demand n} (a : Below u v) (b : Below v w) :
    Below u w := fun i c => Nat.le_trans (a i c) (b i c)

theorem sumMono (u v : Vec Q n) (h : ∀ i, rank (u i) ≤ rank (v i)) :
    rank (total u) ≤ rank (total v) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [total]
    exact addMono _ _ _ _ (h 0) (ih _ _ (fun i => h i.succ))

theorem monotone (M : Mat D m n) {u v : Demand n} (h : Below u v) :
    Below (act M u) (act M v) := by
  intro i c
  unfold act
  rw [total_get,total_get]
  apply sumMono
  intro j
  exact mulMono ((M i j).get c) _ ((u j).get c) _ (Nat.le_refl _) (h j c)

-- Necessary and sufficient, including empty contexts.
theorem endpoints (M : Mat D m n) : Maps G H M ↔
    Below (lo ∘ H) (act M (lo ∘ G)) ∧ Below (act M (hi ∘ G)) (hi ∘ H) := by
  constructor
  · intro s
    exact ⟨(s _ ⟨fun _ _ => Nat.le_refl _,bounds G⟩).1,
           (s _ ⟨bounds G,fun _ _ => Nat.le_refl _⟩).2⟩
  · rintro ⟨l,u⟩ _ ⟨a,b⟩
    exact ⟨l.trans (monotone M a),(monotone M b).trans u⟩

theorem Maps.comp {M : Mat D m n} {N : Mat D p m} (s : Maps G H M) (t : Maps H J N) :
    Maps G J (mul N M) := by
  intro v ok
  rw [← compose]
  exact t _ (s _ ok)

theorem unit (G : Env n) : Maps G G eye := fun v h => by rwa [identity]

def extendEnv (b : Mode) (G : Env n) : Env (n+1) := Fin.cases b G
def lift (M : Mat D m n) : Mat D (m+1) (n+1) :=
  Fin.cases (basis 0) (fun i => Fin.cases 0 (M i))

theorem Maps.lifted {M : Mat D m n} (s : Maps G H M) (b : Mode) :
    Maps (extendEnv b G) (extendEnv b H) (lift M) := by
  intro v h
  have tail := s (fun i => v i.succ) ⟨fun i => h.1 i.succ,fun i => h.2 i.succ⟩
  have top : act (lift M) v 0 = v 0 := select v 0
  have rest (i : Fin m) : act (lift M) v i.succ = act M (fun j => v j.succ) i := by
    change total (fun j => Fin.cases (0 : D) (M i) j * v j) = _
    rw [total]
    simp only [Fin.cases_zero,Fin.cases_succ,Rig.zm,Rig.za]
    rfl
  constructor
  · intro i c
    cases i using Fin.cases with
    | zero => rw [top]; exact h.1 0 c
    | succ i => rw [rest]; exact tail.1 i c
  · intro i c
    cases i using Fin.cases with
    | zero => rw [top]; exact h.2 0 c
    | succ i => rw [rest]; exact tail.2 i c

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
