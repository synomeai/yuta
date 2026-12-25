import research.UK2.Syntax

/-! Normal forms by evaluation. `norm` normalizes a function body before the
arguments are known, so a function that branches on an accumulator takes
exponential time, and its limit counts the longest chain of steps. Here a body
waits, with its environment, until its arguments are there. What depends on a
variable is a stuck value, and `readback` opens the remaining binders. -/
namespace UK2
open YutaUsage (Mode Calls)

inductive Val where
  /-- A variable bound outside the term. -/
  | free (i : Nat)
  /-- The variable of the `l`-th binder that `readback` opened. -/
  | level (l : Nat)
  | global (key : String)
  | univ (l : Nat)
  | fn (env : List Val) (k : Calls) (b : Mode) (a t : Expr)
  | pi (env : List Val) (k : Calls) (b : Mode) (a t : Expr)
  | sigma (env : List Val) (b c : Mode) (a t : Expr)
  | fam (key : String) (args : List Val)
  | node (key : String) (tag : Nat) (args : List Val)
  | pair (s x y : Val)
  /-- These three wait for a value that is not known. -/
  | app (f x : Val)
  | split (x : Val) (env : List Val) (m t : Expr)
  | elim (env : List Val) (key : String) (p : List (List Bool)) (m : Expr) (bs : List Expr) (x : Val)
  deriving Inhabited

namespace Val

section
variable {M : Type → Type} [Monad M]

def call (ev : List Val → Expr → M Val) (f x : Val) : M Val :=
  match f with
  | .fn g _ _ _ t => ev (x::g) t
  | f => pure (.app f x)

def each {α β : Type} (go : α → M β) : List α → M (List β)
  | [] => pure []
  | x::xs => do return (← go x)::(← each go xs)

/-- Give an arm its fields, each recursive one followed by its result. -/
def feed (call : Val → Val → M Val) (again : Val → M Val) : Val → List (Val × Bool) → M Val
  | f,[] => pure f
  | f,(x,r)::xs => do
    let f ← call f x
    if r then feed call again (← call f (← again x)) xs
    else feed call again f xs

/-- The arm for a constructor, when the case analysis can proceed. -/
def arm (k l : String) (p : List (List Bool)) (bs : List Expr) (j n : Nat) :
    Option (Expr × List Bool) :=
  if k = l then
    match bs[j]?,p[j]? with
    | some b,some bits => if bits.length = n then some (b,bits) else none
    | _,_ => none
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
    | .fam k xs => do return .fam k (← each (ev g) xs)
    | .intro k j xs => do return .node k j (← each (ev g) xs)
    | .pack s x y => do return .pair (← ev g s) (← ev g x) (← ev g y)
    | .app f x => do call ev (← ev g f) (← ev g x)
    | .split x m t => do
      match ← ev g x with
      | .pair _ x y => ev (y::x::g) t
      | v => return .split v g m t
    | .elim k p m bs x => do branch g k p m bs (← ev g x)

@[inline] def dispatchLayer (g : List Val) (k : String) (p : List (List Bool))
    (m : Expr) (bs : List Expr) (v : Val) : M Val :=
    match v with
    | .node l j xs =>
      match arm k l p bs j xs.length with
      | some (b,bits) => do
        feed (call ev) (branch g k p m bs) (← ev g b) (xs.zip bits)
      | none => pure (.elim g k p m bs v)
    | v => pure (.elim g k p m bs v)

@[inline] def readLayer (rb : Nat → Val → M Expr)
    (mapVals : (Val → M Expr) → List Val → M (List Expr))
    (mapTerms : (Expr → M Expr) → List Expr → M (List Expr))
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
    | .fam k xs => return .fam k (← mapVals go xs)
    | .node k j xs => return .intro k j (← mapVals go xs)
    | .pair s x y => return .pack (← go s) (← go x) (← go y)
    | .app f x => return .app (← go f) (← go x)
    | .split x g m t =>
      return .split (← go x) (← under g m)
        (← rb (d+2) (← ev (.level (d+1)::.level d::g) t))
    | .elim g k p m bs x =>
      return .elim k p (← shut g m) (← mapTerms (shut g) bs) (← go x)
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
  | n+1,d,v => readLayer (eval n) (readback n) List.mapM List.mapM d v
end Val

/-- The normal form, as `norm` computes it (`UK3.Compute.agrees`). The bound is
on the depth of the recursion, not on the number of steps. -/
def computeAt (n : Nat) (t : Expr) : E Expr := do Val.readback n 0 (← Val.eval n [] t)

/-- Every accepted term has a bound that is enough (`UK3.Compute.ends`). This
one is large enough not to matter in practice. -/
def limit : Nat := 1 <<< 40

abbrev compute := computeAt limit

end UK2
