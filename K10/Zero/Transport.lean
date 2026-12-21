import K10.Zero.Visibility

/- Five contracts, including index. No assumption that observing one use
   of a reusable input licenses substituting a linear resource. -/
namespace Yuta.K10.Z.Transport
open K1 Mixed UseTree
variable {n m p : Nat} {G : Z.Env n} {H : Z.Env m} {J : Z.Env p}
  {M : Mat D m n} {N : Mat D p m}

def low : Z.Mode → D
  | .index => 0
  | .pass b => lo b

def legal (g : Z.Env n) (d : Demand n) :=
  Below (low ∘ g) d ∧ Below d (weight ∘ g)

def safe (g : Z.Env n) (h : Z.Env m) (a : Mat D m n) :=
  ∀ d, legal g d → legal h (act a d)

theorem bounds (g : Z.Env n) : Below (low ∘ g) (weight ∘ g) := by
  intro i c
  simp only [Function.comp_apply]
  cases g i with
  | index => exact Nat.le_refl _
  | pass b => exact Mixed.bounds (fun _ : Fin 1 => b) 0 c

theorem endpoints : safe G H M ↔
    Below (low ∘ H) (act M (low ∘ G)) ∧ Below (act M (weight ∘ G)) (weight ∘ H) := by
  constructor
  · intro s
    exact ⟨(s _ ⟨fun _ _ => Nat.le_refl _,bounds G⟩).1,
           (s _ ⟨bounds G,fun _ _ => Nat.le_refl _⟩).2⟩
  · rintro ⟨l,u⟩ _ ⟨a,b⟩
    exact ⟨l.trans (monotone M a),(monotone M b).trans u⟩

def verify (g : Z.Env n) (h : Z.Env m) (a : Mat D m n) :=
  decide (Below (low ∘ h) (act a (low ∘ g)) ∧ Below (act a (weight ∘ g)) (weight ∘ h))

theorem verify_exact : verify G H M = true ↔ safe G H M := by
  rw [verify,decide_eq_true_eq,endpoints]

theorem safe.comp (s : safe G H M) (t : safe H J N) : safe G J (mul N M) := by
  intro d h
  rw [← compose]
  exact t _ (s _ h)

theorem safe.lifted (s : safe G H M) (b : Z.Mode) :
    safe (Z.extendEnv b G) (Z.extendEnv b H) (Mixed.lift M) := by
  intro v h
  have tail := s (fun i => v i.succ) ⟨fun i => h.1 i.succ,fun i => h.2 i.succ⟩
  have top : act (Mixed.lift M) v 0 = v 0 := select v 0
  have rest (i : Fin m) : act (Mixed.lift M) v i.succ = act M (fun j => v j.succ) i := by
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

-- The closure test uses only logical demand. Scaling by the ghost maximum
-- selects exactly that channel, even inside an erased argument.
def capture (g : Z.Env n) (d : Demand n) :=
  ∀ i, (weight (g i)).get 0 = .many ∨ (d i).get 0 = 0

private theorem scalar (x y : Q) :
    (y = .many ∨ x = 0) ↔ rank (Q.many*x) ≤ rank y := by
  cases x <;> cases y <;> decide

theorem capture_iff {v : Demand n} : capture G v ↔
    Below (fun i => hi .ghostReuse * v i) (weight ∘ G) := by
  constructor
  · intro h i c
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
    · exact (scalar _ _).mp (h i)
    · exact Nat.zero_le _
  · exact fun h i => (scalar _ _).mpr (h i 0)

theorem capture_preserved {d : Demand n}
    (upper : Below (act M (weight ∘ G)) (weight ∘ H)) (cap : capture G d) :
    capture H (act M d) := by
  have h := (monotone M (capture_iff.mp cap)).trans upper
  rw [act_scale] at h
  exact capture_iff.mpr h

theorem capture_sub {x : UseTree.Tree n} {s : Fin n → UseTree.Tree m}
    (ok : safe G H (columns weight s)) (cap : capture G (demand x)) :
    capture H (demand (UseTree.subst s x)) := by
  unfold demand
  rw [matrix]
  exact capture_preserved (endpoints.mp ok).2 cap

end Yuta.K10.Z.Transport
