import Yuta.Ownership_JointRuns
import Yuta.Kernel_DirectEvaluation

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

/-- Recursive requests can allocate, but cannot release an enclosing
region. A release happens only when the caller trims the returned array. -/
def Query.size : Query B → Nat
  | .term _ _ h | .arm _ _ _ _ h => h.size

def Growing (lo : Nat) : Plan B (α × Heap B) → Prop
  | .finish (.ok (_,s)) => lo ≤ s.size
  | .finish (.error _) => True
  | .ask q next => lo ≤ q.size ∧ ∀ r, q.size ≤ r.2.size → Growing r.2.size (next r)

theorem Growing.seq {p : Plan B (α × Heap B)} {k : α × Heap B → Plan B (β × Heap B)}
    {lo} (x : Growing lo p) (y : ∀ v, Growing v.2.size (k v)) : Growing lo (p >>= k) := by
  induction p generalizing lo with
  | finish e =>
    cases e with
    | error => exact True.intro
    | ok v =>
      have mono {t : Plan B (β × Heap B)} {m n} (le : m ≤ n) (g : Growing n t) :
          Growing m t := by
        cases t with
        | finish ans => cases ans with
          | error => trivial
          | ok => exact Nat.le_trans le g
        | ask => exact ⟨Nat.le_trans le g.1,g.2⟩
      exact mono x (y v)
  | ask q next ih =>
    exact ⟨x.1,fun r le => ih r (x.2 r le)⟩

/-- The proof follows only continuations reached by successful requests.
It includes the heap passed to each child and every intermediate return. -/
def Plan.visits (go : Query B → E (Result B)) (child : Query B → Nat → Prop) :
    Plan B (Result B) → Nat → Prop
  | .finish (.ok v), k => k = v.2.size
  | .finish (.error _), _ => False
  | .ask q next, k => k = q.size ∨ child q k ∨
      ∃ v, go q = .ok v ∧ (next v).visits go child k

def visits (rule : List Ptr → B → Action B Ptr) : Nat → Query B → Nat → Prop
  | 0,_ => fun _ => False
  | n+1,.term g f h => (rule g f h).visits (bounded rule n) (visits rule n)
  | n+1,.arm g rs bs p h => (selectArm g rs bs p h).visits (bounded rule n) (visits rule n)

def Peaks (lo hi : Nat) (seen : Nat → Prop) :=
  lo ≤ hi ∧ seen hi ∧ ∀ k, seen k → k ≤ hi

theorem Growing.finish {lo} {p : Plan B (Result B)} {go : Query B → E (Result B)}
    {child : Query B → Nat → Prop} (g : Growing lo p)
    (step : ∀ q r, go q = .ok r → Peaks q.size r.2.size (child q))
    {r} (hit : foldPlan go p = .ok r) : Peaks lo r.2.size (p.visits go child) := by
  induction p generalizing lo with
  | finish e => cases hit; exact ⟨g,rfl,fun _ e => Nat.le_of_eq e⟩
  | ask q next ih =>
    rw [foldPlan] at hit
    cases e : go q with
    | error => rw [e] at hit; contradiction
    | ok v =>
      rw [e] at hit
      obtain ⟨le,_,bound⟩ := step q v e
      obtain ⟨last,seen,after⟩ := ih v (g.2 v le) hit
      have before := Nat.le_trans le last
      refine ⟨Nat.le_trans g.1 before,.inr (.inr ⟨v,e,seen⟩),?_⟩
      rintro k (rfl|inside|⟨w,eq,later⟩)
      · exact before
      · exact Nat.le_trans (bound _ inside) last
      · cases e.symm.trans eq
        exact after _ later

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
