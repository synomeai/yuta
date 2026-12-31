import research.ResourceConservation
namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (Mode D Q rank Demand Below act monotone)

def bound (g : Ctx) (f : Mode → D) : Demand g.length := fun i => f (g.get i).mode
def restrict (h : Ctx) {n} (M : Nat → Fin n → D) : YutaUsage.Mat D h.length n :=
  fun i => M i.val

-- Two finite tests of the declared frame, independent of the source term.
structure Endpoints (g h : Ctx) (M : Nat → Fin g.length → D) : Prop where
  lower : Below (bound h Mode.low) (act (restrict h M) (bound g Mode.low))
  upper : Below (act (restrict h M) (bound g Mode.weight)) (bound h Mode.weight)

variable {g h : Ctx} {M : Nat → Fin g.length → D}
theorem Endpoints.budget (w : Endpoints g h M) (u : Uses) (ok : InBudget g u) :
    InBudget h (matrix M u) := by
  let v : Demand g.length := fun i => u i.val
  have low : Below (bound g Mode.low) v := fun i c => (ok i c).1
  have high : Below v (bound g Mode.weight) := fun i c => (ok i c).2
  exact fun i c => ⟨(w.lower.trans (monotone _ low)) i c,
    ((monotone _ high).trans w.upper) i c⟩

theorem Endpoints.capture (w : Endpoints g h M) (u : Uses) (ok : Capture g u) :
    Capture h (matrix M u) := by
  have scalar : ∀ a b : Q, (b = .many ∨ a = 0) ↔ rank (Q.many*a) ≤ rank b := by
    intro a b; cases a <;> cases b <;> decide
  let v : Demand g.length := fun i => u i.val
  let ghost := Mode.weight (.pass .ghostReuse)
  have pre : Below (fun i => ghost * v i) (bound g Mode.weight) := by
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
  funext j
  unfold matrix
  rw [← YutaUsage.select (M j) i]
  apply congrArg YutaUsage.total
  funext k
  rw [YutaUsage.Rig.mc]
  simp only [delta,YutaUsage.basis,beq_iff_eq,Fin.ext_iff]
  split <;> split <;> first | rfl | grind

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
    Judges d h (run s t) (run s q.expected) ∧
    ∃ u, q.measure d t true = .ok u ∧ Spends d h (run s t) (matrix A u) ∧
      InBudget (resources d h) (matrix A u) :=
  conservation ok ⟨w.typed,⟨matrixLinear A,w.globalUse,w.endpoints.capture⟩,w.localUse⟩
    w.endpoints.budget

#print axioms preservation
end Yuta.Metatheory

namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (Mode D)

-- For matrices the bounds used above characterize universal budget safety.
theorem necessary {g h : Ctx} {M : Nat → Fin g.length → D}
    (safe : ∀ u, InBudget g u → InBudget h (matrix M u)) : Endpoints g h M := by
  let point := fun (f : Mode → D) (j : Nat) =>
    if lt : j < g.length then f (g.get ⟨j,lt⟩).mode else 0
  have project (f : Mode → D) (j : Fin g.length) :
      point f j.val = bound g f j := by simp [point,j.isLt,bound]
  have lower : InBudget g (point Mode.low) := by
    intro i
    rw [project]
    exact fun c => ⟨Nat.le_refl _,YutaUsage.bounds _ c⟩
  have upper : InBudget g (point Mode.weight) := by
    intro i
    rw [project]
    exact fun c => ⟨YutaUsage.bounds _ c,Nat.le_refl _⟩
  have eq (f : Mode → D) (i : Fin h.length) :
      matrix M (point f) i.val = YutaUsage.act (restrict h M) (bound g f) i := by
    simp only [matrix,project]
    rfl
  constructor
  · intro i c
    have p := (safe _ lower i c).1
    rw [eq] at p
    exact p
  · intro i c
    have p := (safe _ upper i c).2
    rw [eq] at p
    exact p

#print axioms necessary
end Yuta.Metatheory
