import Yuta.Ownership.JointRuns
import Yuta.Kernel.DirectEvaluation

/-! Recursive requests and their composition depend only on the type of
a stored function body. No request is built by the direct workers. -/
namespace AutoRegion.Joint.Driver
open Yuta.Term Surface.Machine
open Yuta.Decision.Direct (Succeeds)

abbrev Heap (B : Type) := Array (BoxOf B)
abbrev Result (B : Type) := Ptr × Heap B

inductive Query (B : Type) where
  | term (g : List Ptr) (c : B) (h : Heap B)
  | arm (g : List Ptr) (rs : List (List Bool)) (bs : List B) (p : Ptr) (h : Heap B)

inductive Plan (B α : Type) where
  | finish (answer : E α)
  | ask (q : Query B) (next : Result B → Plan B α)

variable {B α β : Type}

def Plan.seq (p : Plan B α) (f : α → Plan B β) : Plan B β :=
  match p with
  | .finish (.ok a) => f a
  | .finish (.error e) => .finish (.error e)
  | .ask q k => .ask q fun a => (k a).seq f

instance : Monad (Plan B) where
  pure x := .finish (.ok x)
  bind := Plan.seq

abbrev Action (B : Type) := StateT (Heap B) (Plan B)

def saveCell (b : BoxOf B) : Action B Ptr := fun h => .finish (.ok (some h.size,h.push b))
def readCell : Ptr → Action B (Option (BoxOf B))
  | none => pure none
  | some i => fun h => match h[i]? with
    | none => .finish (.error "invalid address")
    | some b => .finish (.ok (some b,h))

def term (g : List Ptr) (c : B) : Action B Ptr := fun h => .ask (.term g c h) pure
def arm (g : List Ptr) (rs : List (List Bool)) (bs : List B) (p : Ptr) : Action B Ptr :=
  fun h => .ask (.arm g rs bs p h) pure

def enter (f x : Ptr) : Action B Ptr := applyWith readCell term f x

def selectArm (g : List Ptr) (rs : List (List Bool)) (bs : List B) (p : Ptr) : Action B Ptr :=
  readCell p >>= fun
    | some (.node _ j xs) =>
      Eval.select rs bs j (fun _ => pure none) fun bits b =>
        term g b >>= fun f => feed enter (arm g rs bs) f (xs.zip bits)
    | _ => pure none

noncomputable def foldPlan (go : Query B → E (Result B)) : Plan B α → E α
  | .finish r => r
  | .ask q k => go q >>= fun x => foldPlan go (k x)

/-- A request with no further work returns the worker's answer, including errors. -/
theorem foldAsk (go : Query B → E (Result B)) (q : Query B) :
    foldPlan go (.ask q pure) = go q := by
  change (go q >>= fun x => Except.ok x) = _
  cases go q <;> rfl

theorem foldBind (go : Query B → E (Result B)) (p : Plan B α) (k : α → Plan B β) :
    foldPlan go (p >>= k) = (foldPlan go p >>= fun a => foldPlan go (k a)) := by
  induction p with
  | finish r => cases r <;> rfl
  | ask q f ih =>
    change (go q >>= fun x => foldPlan go (f x >>= k)) = _
    rw [foldPlan,bind_assoc]
    simp only [ih]

/-- Observation bound for any body representation. Only the term layer
depends on the representation. Branch dispatch is shared with the direct worker. -/
noncomputable def bounded (layer : List Ptr → B → Action B Ptr) :
    Nat → Query B → E (Result B)
  | 0,_ => .error tooDeep
  | n+1,.term g f h => foldPlan (bounded layer n) (layer g f h)
  | n+1,.arm g rs bs p h => foldPlan (bounded layer n) (selectArm g rs bs p h)

abbrev Ready (run : Nat → Query B → E (Result B)) (q : Query B) :=
  ∃ i, Succeeds (run i q)

/-- A successful bound decreases at each recursive request. -/
theorem wellFounded {old : Nat → Query B → E (Result B)}
    (zero : ∀ q, ¬ Succeeds (old 0 q)) :
    WellFounded (fun a b : {q // Ready old q} =>
      ∀ i, Succeeds (old (i+1) b.val) → Succeeds (old i a.val)) := by
  constructor
  intro q
  obtain ⟨i,h⟩ := q.property
  induction i generalizing q with
  | zero => exact (zero _ h).elim
  | succ i ih => exact .intro q fun c lt => ih c (lt i h)

end AutoRegion.Joint.Driver
