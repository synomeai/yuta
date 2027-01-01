import Yuta.Ownership_JointPlan

/-! The two recursive continuations run on the original arguments. The bound
and the request that justifies each recursive call occur only in proofs. -/
namespace AutoRegion.Joint.Driver
open Yuta.Term Surface.Machine
open Yuta.Decision.Direct (Succeeds Answer)

variable {B α β : Type}

/-- The bounded semantics is used only in proofs, including recursive list workers. -/
abbrev EvalAt (B : Type) := Erased (Nat → Query B → E (Result B))
abbrev Rooted (o : EvalAt B) := {q : Query B // Ready o.out q}
def Child (o : EvalAt B) (c q : Query B) := ∀ i, Succeeds (o.out (i+1) q) → Succeeds (o.out i c)
def Under (o : EvalAt B) (a b : Rooted o) := Child o a.val b.val
abbrev Good {o : EvalAt B} (q : Rooted o) (i : Nat) := Succeeds (o.out (i+1) q.val)

variable {o : EvalAt B}

structure Calls (q : Rooted o) where
  term : ∀ g f h, Ready o.out (.term g f h) → Child o (.term g f h) q.val → Answer o.out (.term g f h)
  arm : ∀ g rs bs p h, Ready o.out (.arm g rs bs p h) → Child o (.arm g rs bs p h) q.val →
    Answer o.out (.arm g rs bs p h)

abbrev Work (o : EvalAt B) (p : Plan B α) := ∀ (q : Erased (Rooted o)), Calls q.out →
  (∀ i, Good q.out i → Succeeds (foldPlan (o.out i) p)) →
  {a : α // ∀ i, Good q.out i → foldPlan (o.out i) p = .ok a}
/-- Every executable operation certifies its allocation discipline.
The second component is erased, including in recursive continuations. -/
abbrev Act (o : EvalAt B) (a : Action B α) :=
  ∀ h, {_w : Work o (a h) // Growing h.size (a h)}

def pureW (x : α) : Work o (.finish (.ok x)) := fun _ _ _ => ⟨x,fun _ _ => rfl⟩

class AtZero (o : EvalAt B) : Prop where
  fails : ∀ q, ¬ Succeeds (o.out 0 q)

variable [hz : AtZero o]
include hz in
theorem live (q : Erased (Rooted o)) : ∃ i, Good q.out i := by
  obtain ⟨i,h⟩ := q.out.property
  cases i with
  | zero => exact (hz.fails _ h).elim
  | succ i => exact ⟨i,h⟩

@[inline] def ask {c : Query B}
    (pick : ∀ q : Erased (Rooted o), Calls q.out → Ready o.out c → Child o c q.out.val → Answer o.out c) :
    Work o (.ask c pure) := fun q go need =>
  have eq := fun i => foldAsk (o.out i) c
  have lt : Child o c q.out.val := fun i h => eq i ▸ need i h
  let a := pick q go (by obtain ⟨i,h⟩ := live q; exact ⟨i,lt i h⟩) lt
  ⟨a.val,fun i h => (eq i).trans (a.property i (lt i h))⟩

@[inline] def chain {p : Plan B α} {k : α → Plan B β} (a : Work o p) (b : ∀ x, Work o (k x)) :
    Work o (p >>= k) := fun q go need =>
  let v := a q go (by
    intro i h
    obtain ⟨r,u⟩ := need i h
    rw [foldBind] at u
    cases e : foldPlan (o.out i) p with
    | ok x => exact ⟨x,rfl⟩
    | error => rw [e] at u; contradiction)
  have e : ∀ i, Good q.out i → foldPlan (o.out i) (p >>= k) = foldPlan (o.out i) (k v.val) := by
    intro i h
    rw [foldBind,v.property i h]; rfl
  let w := b v.val q go (fun i h => (e i h) ▸ need i h)
  ⟨w.val,fun i h => (e i h).trans (w.property i h)⟩

-- Fully apply chain and ask inside the subtype. Partial applications
-- would capture the proof's plan and keep an extra reference to the heap.
@[inline] def seq {a : Action B α} {k : α → Action B β} (x : Act o a) (y : ∀ v, Act o (k v)) :
    Act o (a >>= k) := fun h =>
  ⟨fun q go need => chain (p := a h) (k := fun z : α × Heap B => k z.1 z.2) (x h).val (fun z => (y z.1 z.2).val) q go need,
    Growing.seq (k := fun z => k z.1 z.2) (x h).property fun z => (y z.1 z.2).property⟩
def ret (x : α) : Act o (pure x) := fun h => ⟨pureW (x,h),Nat.le_refl _⟩
def save (c : BoxOf B) : Act o (saveCell c) := fun h =>
  ⟨pureW (some h.size,h.push c),by simp [saveCell,Growing]⟩
def read (p : Ptr) : Act o (readCell p) := by
  intro h
  cases p with
  | none => exact ⟨pureW (none,h),Nat.le_refl _⟩
  | some i =>
    simp only [readCell]
    cases h[i]? with
    | some b => exact ⟨pureW (some b,h),Nat.le_refl _⟩
    | none =>
      refine ⟨?_,True.intro⟩
      exact fun q _ need => False.elim (by
        obtain ⟨i,h⟩ := live q
        obtain ⟨x,e⟩ := need i h
        contradiction)
def ev (g f) : Act o (term g f) := fun h =>
  ⟨fun q go need => ask (c := .term g f h) (fun _ go => go.term g f h) q go need,Nat.le_refl _,fun _ _ => Nat.le_refl _⟩
def ar (g rs bs p) : Act o (arm g rs bs p) := fun h =>
  ⟨fun q go need => ask (c := .arm g rs bs p h) (fun _ go => go.arm g rs bs p h) q go need,Nat.le_refl _,fun _ _ => Nat.le_refl _⟩
def call (f x) : Act o (enter f x) := by
  unfold enter applyWith
  refine seq (read f) ?_
  rintro (_|(_|_|⟨g,b⟩)) <;> first | exact ret none | exact ev (x::g) b

def args (g : List Ptr) (xs : List B) (acc : List Ptr) :
    Act o (List.mapM.loop (term g) xs acc) := by
  cases xs with
  | nil => exact ret acc.reverse
  | cons x xs =>
    rw [List.mapM.loop]
    exact seq (ev g x) (fun a => args g xs (a::acc))

def fields (g rs bs f xs) : Act o (feed enter (arm g rs bs) f xs) := by
  cases xs with
  | nil => exact ret f
  | cons z xs =>
    obtain ⟨x,b⟩ := z
    rw [feed]
    refine seq (call f x) fun a => ?_
    cases b
    · exact fields g rs bs a xs
    · exact seq (ar g rs bs x) fun v => seq (call a v) fun u => fields g rs bs u xs

def stepArm (g rs bs p) : Act o (selectArm g rs bs p) := by
  unfold selectArm
  refine seq (read p) ?_
  rintro (_|(⟨_,j,xs⟩|_|_)) <;> try exact ret none
  simp only [Eval.select]
  cases rs[j]? <;> cases bs[j]? <;> try exact ret none
  exact seq (ev g _) fun f => fields g rs bs f _

include hz in
theorem bounded_peak {rule : List Ptr → B → Action B Ptr}
    (step : ∀ g f, Act o (rule g f)) (n : Nat) (q : Query B) (r : Result B)
    (hit : bounded rule n q = .ok r) : Peaks q.size r.2.size (visits rule n q) := by
  induction n generalizing q r with
  | zero => contradiction
  | succ n ih =>
    cases q with
    | term g f h => exact (step g f h).property.finish ih hit
    | arm g rs bs p h => exact (stepArm (o := o) g rs bs p h).property.finish ih hit

@[inline] def close (q : Rooted o) {p : Erased (Plan B (Result B))}
    (eqn : ∀ i, o.out (i+1) q.val = foldPlan (o.out i) p.out)
    (work : Work o p.out) (go : Calls q) : Answer o.out q.val :=
  have eq : (Erased.mk q).out = q := Erased.out_mk _
  let a := work (.mk q) (eq.symm ▸ go) (by rw [eq]; exact fun i h => eqn i ▸ h)
  ⟨a.val,by
    intro n h
    cases n with
    | zero => exact (hz.fails _ h).elim
    | succ i => rw [eqn]; exact a.property i (by rw [eq]; exact h)⟩

variable {layer : Erased (List Ptr → B → Action B Ptr)}
  (step : ∀ g f, Act o (layer.out g f))
  (termEq : ∀ g f h i, o.out (i+1) (.term g f h) = foldPlan (o.out i) (layer.out g f h))
  (armEq : ∀ g rs bs p h i, o.out (i+1) (.arm g rs bs p h) = foldPlan (o.out i) (selectArm g rs bs p h))

local instance [z : AtZero o] : WellFoundedRelation (Rooted o) := ⟨Under o, wellFounded z.fails⟩

-- Specialize all three fixed parameters so the recursive continuations
-- capture neither an evaluator nor an erased placeholder.
mutual
@[specialize o layer step] def direct (g f h) (ok : Ready o.out (.term g f h)) : Answer o.out (.term g f h) :=
  close ⟨.term g f h,ok⟩ (p := .mk (layer.out g f h))
    (by rw [Erased.out_mk]; exact termEq g f h)
    (by rw [Erased.out_mk]; exact (step g f h).val)
    ⟨fun u x s a _ => direct u x s a,fun u r b p s a _ => branch u r b p s a⟩
termination_by (⟨.term g f h,ok⟩ : Rooted o)
decreasing_by all_goals assumption
@[specialize o layer step] def branch (g rs bs p h) (ok : Ready o.out (.arm g rs bs p h)) : Answer o.out (.arm g rs bs p h) :=
  close ⟨.arm g rs bs p h,ok⟩ (p := .mk (selectArm g rs bs p h))
    (by rw [Erased.out_mk]; exact armEq g rs bs p h)
    (by rw [Erased.out_mk]; exact (stepArm (o := o) g rs bs p h).val)
    ⟨fun u x s a _ => direct u x s a,fun u r b y s a _ => branch u r b y s a⟩
termination_by (⟨.arm g rs bs p h,ok⟩ : Rooted o)
decreasing_by all_goals assumption
end

end AutoRegion.Joint.Driver
