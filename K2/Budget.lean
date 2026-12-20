import K2.Grades

/-! K1c. Uniform substitution on mixed resource contexts. -/
namespace Yuta.Mixed
open K1

inductive Mode where
  | linear | erased | reuse | ghostReuse
  deriving DecidableEq, Repr

abbrev Env (n : Nat) := Fin n → Mode
def lo : Mode → D
  | .linear => 1
  | .erased => pair 1 0 (by decide)
  | _ => 0
def hi : Mode → D
  | .linear => 1
  | .erased => pair 1 0 (by decide)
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

instance (v w : Demand n) : Decidable (Below v w) := by
  unfold Below
  infer_instance

def checkBounds (G : Env n) (H : Env m) (M : Mat D m n) : Bool :=
  decide (Below (lo ∘ H) (act M (lo ∘ G)) ∧ Below (act M (hi ∘ G)) (hi ∘ H))

theorem checkBounds_exact (M : Mat D m n) : checkBounds G H M = true ↔ Maps G H M := by
  rw [checkBounds,decide_eq_true_eq,endpoints]

end Yuta.Mixed
