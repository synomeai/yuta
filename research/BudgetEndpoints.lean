import research.ResourceConservation

open Yuta.Typing.Ordered (asSig)
namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (Grant D Q rank Demand act monotone)

def bound (g : Ctx) (f : Grant → D) : Demand g.length := fun i => f (g.get i).mode
def restrict (h : Ctx) {n} (M : Nat → Fin n → D) : YutaUsage.Mat D h.length n :=
  fun i => M i.val

-- Two finite tests of the declared frame, independent of the source term.
structure Endpoints (g h : Ctx) (M : Nat → Fin g.length → D) : Prop where
  lower : YutaUsage.Below (bound h Grant.low) (act (restrict h M) (bound g Grant.low))
  upper : YutaUsage.Below (act (restrict h M) (bound g Grant.weight)) (bound h Grant.weight)

variable {g h : Ctx} {M : Nat → Fin g.length → D}
theorem Endpoints.budget (w : Endpoints g h M) (u : Uses) (ok : InBudget g u) :
    InBudget h (matrix M u) := by
  let v : Demand g.length := fun i => u i.val
  have low : YutaUsage.Below (bound g Grant.low) v := fun i c => (ok i c).1
  have high : YutaUsage.Below v (bound g Grant.weight) := fun i c => (ok i c).2
  exact fun i c => ⟨(w.lower.trans (monotone _ low)) i c,
    ((monotone _ high).trans w.upper) i c⟩

theorem Endpoints.capture (w : Endpoints g h M) (u : Uses) (ok : Capture g u) :
    Capture h (matrix M u) := by
  have scalar : ∀ a b : Q, b + a = b ↔ rank (Q.many*a) ≤ rank b := by
    intro a b; cases a <;> cases b <;> decide
  let v : Demand g.length := fun i => u i.val
  let ghost := Grant.weight (.ghostReuse)
  have pre : YutaUsage.Below (fun i => ghost * v i) (bound g Grant.weight) := by
    intro i c
    match c with
    | 0 => exact (scalar _ _).mp (ok i.val (g.get i) (List.getElem?_eq_getElem i.isLt))
    | 1 => exact Nat.zero_le _
  have post := (monotone (restrict h M) pre).trans w.upper
  rw [YutaUsage.act_scale] at post
  intro i b found
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp found
  subst b
  exact (scalar _ _).mpr (post ⟨i,lt⟩ 0)

theorem column {n} (M : Nat → Fin n → D) (i : Fin n) :
    matrix M (delta i.val) = fun j => M j i := by
  unfold matrix
  rw [show (fun j : Fin n => delta i.val j.val) = YutaUsage.basis i by
    funext j
    simp only [delta,YutaUsage.basis,beq_iff_eq,Fin.ext_iff,eq_comm (a := i.val)]]
  exact YutaUsage.act_basis M i

-- Each local column is the actual demand of its image. Global references
-- remain global references, with their slot adjusted by the new local depth.
structure Admissible (d : Env) (s : Sub) (g h : Ctx)
    (M : Nat → Fin (resources d g).length → D) : Prop where
  typed : Maps d s g h
  localUse : ∀ i b, g[i]? = some b → Spends d h (s i) (matrix M (delta i))
  globalUse : ∀ e i, (e,i) ∈ d.globals.zipIdx →
    matrix M (delta (g.length+i)) = delta (h.length+i)
  endpoints : Endpoints (resources d g) (resources d h) M

theorem preservation {d : Env} {q : Request} {t s}
    {A : Nat → Fin (resources d q.ctx).length → D}
    (ok : q.check d t = .ok ()) (w : Admissible d s q.ctx h A) :
    Yuta.Typing.Types (asSig d) h (run s t) (run s q.expected) ∧
    ∃ u, q.measure d t true = .ok u ∧ Spends d h (run s t) (matrix A u) ∧
      InBudget (resources d h) (matrix A u) :=
  conservation ok ⟨w.typed,⟨matrixLinear A,w.globalUse,w.endpoints.capture⟩,w.localUse⟩
    w.endpoints.budget

#print axioms preservation

-- For matrices the bounds used above characterize universal budget safety.
theorem necessary {g h : Ctx} {M : Nat → Fin g.length → D}
    (safe : ∀ u, InBudget g u → InBudget h (matrix M u)) : Endpoints g h M := by
  let point := fun (f : Grant → D) (j : Nat) =>
    if lt : j < g.length then f (g.get ⟨j,lt⟩).mode else 0
  have project (f : Grant → D) (j : Fin g.length) :
      point f j.val = bound g f j := by simp [point,j.isLt,bound]
  have lower : InBudget g (point Grant.low) := by
    intro i
    rw [project]
    exact fun c => ⟨Nat.le_refl _,YutaUsage.bounds _ c⟩
  have upper : InBudget g (point Grant.weight) := by
    intro i
    rw [project]
    exact fun c => ⟨YutaUsage.bounds _ c,Nat.le_refl _⟩
  have eq (f : Grant → D) (i : Fin h.length) :
      matrix M (point f) i.val = YutaUsage.act (restrict h M) (bound g f) i := by
    exact congrArg (fun v => YutaUsage.act M v i.val) (funext (project f))
  exact ⟨fun i c => by simpa only [eq,bound] using (safe _ lower i c).1,
    fun i c => by simpa only [eq,bound] using (safe _ upper i c).2⟩

#print axioms necessary
end Yuta.Metatheory
