import Yuta.Kernel.Syntax

/-! Normal forms by evaluation. A function body
waits, with its environment, until its arguments are there. What depends on a
variable is a stuck value, and `readback` opens the remaining binders. -/
namespace Yuta.Term
open YutaUsage (Grant Calls)

inductive Val where
  /-- A variable bound outside the term. -/
  | free (i : Nat)
  /-- The variable of the `l`-th binder that `readback` opened. -/
  | level (l : Nat)
  | global (key : String)
  | univ (l : Nat)
  | fn (env : List Val) (k : Calls) (b : Grant) (a t : Expr)
  | pi (env : List Val) (k : Calls) (b : Grant) (a t : Expr)
  | sigma (env : List Val) (b c : Grant) (a t : Expr)
  | fam (key : String) (args : List Val)
  | node (key : String) (tag : Nat) (args : List Val)
  | pair (s x y : Val)
  /-- These three wait for a value that is not known. -/
  | app (f x : Val)
  | split (x : Val) (env : List Val) (m t : Expr)
  | elim (env : List Val) (key : String) (p : List (List Bool)) (m : Expr) (bs : List Expr) (x : Val)
  deriving Inhabited

/- The computational rules use only an environment, the recursive calls
and the operations on a value. The normalizer, emitted code and addressed
execution supply different representations of these arguments. -/
namespace Eval
variable {M : Type → Type} [Monad M] {T V : Type}

@[inline] abbrev beta (ev : List V → T → M V) (x : V) (env : List V) (body : T) :=
  ev (x::env) body

-- Pair construction and application evaluate their operands left to right.
@[inline] abbrev binary (go : T → M V) (op : V → V → M V) (a b : T) : M V := do
  op (← go a) (← go b)

@[inline] abbrev split (ev : List V → T → M V) (g : List V) (x body : T)
    (inspect : V → (V → V → M V) → M V) : M V := do
  inspect (← ev g x) fun a b => ev (b::a::g) body

@[inline] abbrev select {R : Type} (rs : List (List Bool)) (bs : List T) (j : Nat)
    (miss : Unit → R) (hit : List Bool → T → R) : R :=
  match rs[j]?,bs[j]? with
  | some bits,some b => hit bits b
  | _,_ => miss ()

/-- A recursive field is followed immediately by its induction hypothesis.
Only the demand for that hypothesis can depend on the partially applied arm. -/
@[inline] abbrev field (call : V → V → M V) (again : V → V → M V)
    (f x : V) (recursive : Bool) (next : V → M V) : M V := do
  let u ← call f x
  if recursive then next (← call u (← again u x)) else next u

/-- One recursion for strict and demand-driven elimination. The partially
applied arm chooses the demand for the induction hypothesis. Missing fields
or routes stop the fold, as in List.zip. -/
@[specialize] def fields (call again : V → V → M V) :
    V → List V → List Bool → M V
  | f,x::xs,r::rs => field call again f x r fun u => fields call again u xs rs
  | f,_,_ => pure f

/-- Evaluate the selected arm before feeding its fields. Selection and the
representation of an unknown scrutinee belong to the caller. -/
@[inline] abbrev applyArm (go : T → M V)
    (consume : V → List V → List Bool → M V) (arm : T) (xs : List V) (bits : List Bool) : M V := do
  consume (← go arm) xs bits

end Eval

namespace Val

section
variable {M : Type → Type} [Monad M]

def call (ev : List Val → Expr → M Val) (f x : Val) : M Val :=
  match f with
  | .fn g _ _ _ t => Eval.beta ev x g t
  | f => pure (.app f x)

/-- Give an arm its fields, each recursive one followed by its result.
The order is common to normalization, erased values and addresses. -/
@[specialize] def feed {α : Type} (call : α → α → M α) (again : α → M α) :
    α → List (α × Bool) → M α
  | f,[] => pure f
  | f,(x,r)::xs => Eval.field call (fun _ => again) f x r fun u => feed call again u xs

/-- Existing proofs reason about paired fields. Execution traverses both
lists together, even when one list ends before the other. -/
@[inline] def strictFields {α : Type} (call : α → α → M α) (again : α → M α)
    (f : α) (xs : List α) (bits : List Bool) := feed call again f (xs.zip bits)

@[inline] def strictLoop {α : Type} (call : α → α → M α) (again : α → M α) :=
  Eval.fields call (fun _ => again)

@[csimp] theorem strictFields_eq : @strictFields = @strictLoop := by
  funext M inst α call again f xs bits
  unfold strictLoop
  induction xs generalizing f bits with
  | nil => cases bits <;> rfl
  | cons x xs ih =>
    cases bits with
    | nil => rfl
    | cons r rs =>
      unfold strictFields at *
      simp only [List.zip_cons_cons,feed,Eval.fields,ih]

/-- The arm for a constructor, when the case analysis can proceed. -/
def arm (k l : String) (p : List (List Bool)) (bs : List Expr) (j n : Nat) :
    Option (Expr × List Bool) :=
  if k = l then
    Eval.select p bs j (fun _ => none) fun bits b =>
      if bits.length = n then some (b,bits) else none
  else none

-- Both the bounded interpreter and the accessible interpreter supply
-- recursive calls to these same rules.
variable (ev : List Val → Expr → M Val)
  (branch : List Val → String → List (List Bool) → Expr → List Expr → Val → M Val)

@[inline] def evalLayer (g : List Val) (t : Expr) : M Val :=
    match t with
    | .var i => pure ((g[i]?).getD (.free (i-g.length)))
    | .global k => pure (.global k)
    | .univ l => pure (.univ l)
    | .lam k b a t => pure (.fn g k b a t)
    | .pi k b a t => pure (.pi g k b a t)
    | .sigma b c a t => pure (.sigma g b c a t)
    | .fam k xs => do return .fam k (← xs.mapM (ev g))
    | .intro k j xs => do return .node k j (← xs.mapM (ev g))
    | .pack s x y => do
      let a ← ev g s
      Eval.binary (ev g) (fun u v => pure (.pair a u v)) x y
    | .app f x => Eval.binary (ev g) (call ev) f x
    | .split x m t => Eval.split ev g x t fun v next =>
      match v with
      | .pair _ a b => next a b
      | v => pure (.split v g m t)
    | .elim k p m bs x => do branch g k p m bs (← ev g x)

@[inline] def dispatchLayer (g : List Val) (k : String) (p : List (List Bool))
    (m : Expr) (bs : List Expr) (v : Val) : M Val :=
    match v with
    | .node l j xs =>
      match arm k l p bs j xs.length with
      | some (b,bits) =>
        Eval.applyArm (ev g) (strictFields (call ev) (branch g k p m bs)) b xs bits
      | none => pure (.elim g k p m bs v)
    | v => pure (.elim g k p m bs v)

@[inline] def readLayer (rb : Nat → Val → M Expr)
    (d : Nat) (v : Val) : M Expr := do
    let go := rb d
    let shut := fun g t => do go (← ev g t)
    let under := fun g t => do rb (d+1) (← ev (.level d::g) t)
    match v with
    | .free i => return .var (d+i)
    | .level l => return .var (d-1-l)
    | .global k => return .global k
    | .univ l => return .univ l
    | .fn g k b a t => return .lam k b (← shut g a) (← under g t)
    | .pi g k b a t => return .pi k b (← shut g a) (← under g t)
    | .sigma g b c a t => return .sigma b c (← shut g a) (← under g t)
    | .fam k xs => return .fam k (← xs.mapM go)
    | .node k j xs => return .intro k j (← xs.mapM go)
    | .pair s x y => return .pack (← go s) (← go x) (← go y)
    | .app f x => return .app (← go f) (← go x)
    | .split x g m t =>
      return .split (← go x) (← under g m)
        (← rb (d+2) (← ev (.level (d+1)::.level d::g) t))
    | .elim g k p m bs x =>
      return .elim k p (← shut g m) (← bs.mapM (shut g)) (← go x)
end

mutual
def eval : Nat → List Val → Expr → E Val
  | 0,_,_ => throw conversionExhausted
  | n+1,g,t => evalLayer (eval n) (dispatch n) g t

def dispatch : Nat → List Val → String → List (List Bool) → Expr → List Expr → Val → E Val
  | 0,_,_,_,_,_,_ => throw conversionExhausted
  | n+1,g,k,p,m,bs,v => dispatchLayer (eval n) (dispatch n) g k p m bs v
end

def readback : Nat → Nat → Val → E Expr
  | 0,_,_ => throw conversionExhausted
  | n+1,d,v => readLayer (eval n) (readback n) d v
end Val

/-- Successful evaluations agree across bounds (`Yuta.Metatheory.Compute.agrees`). The bound is
on the depth of the recursion, not on the number of steps. -/
def computeAt (n : Nat) (t : Expr) : E Expr := do Val.readback n 0 (← Val.eval n [] t)

/-- Every accepted term has a bound that is enough (`Yuta.Metatheory.Compute.ends`). This
one is large enough not to matter in practice. -/
def limit : Nat := 1 <<< 40

abbrev compute := computeAt limit

end Yuta.Term
