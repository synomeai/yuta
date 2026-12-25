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

def call (ev : List Val → Expr → E Val) (f x : Val) : E Val :=
  match f with
  | .fn g _ _ _ t => ev (x::g) t
  | f => .ok (.app f x)

def each (go : Expr → E Val) : List Expr → E (List Val)
  | [] => .ok []
  | x::xs => do return (← go x)::(← each go xs)

/-- Give an arm its fields, each recursive one followed by its result. -/
def feed (call : Val → Val → E Val) (again : Val → E Val) : Val → List (Val × Bool) → E Val
  | f,[] => .ok f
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

mutual
def eval : Nat → List Val → Expr → E Val
  | 0,_,_ => throw conversionExhausted
  | n+1,g,t => match t with
    | .var i => .ok ((g[i]?).getD (.free (i-g.length)))
    | .global k => .ok (.global k)
    | .univ l => .ok (.univ l)
    | .lam k b a t => .ok (.fn g k b a t)
    | .pi k b a t => .ok (.pi g k b a t)
    | .sigma b c a t => .ok (.sigma g b c a t)
    | .fam k xs => do return .fam k (← each (eval n g) xs)
    | .intro k j xs => do return .node k j (← each (eval n g) xs)
    | .pack s x y => do return .pair (← eval n g s) (← eval n g x) (← eval n g y)
    | .app f x => do call (eval n) (← eval n g f) (← eval n g x)
    | .split x m t => do
      match ← eval n g x with
      | .pair _ x y => eval n (y::x::g) t
      | v => return .split v g m t
    | .elim k p m bs x => do dispatch n g k p m bs (← eval n g x)

def dispatch : Nat → List Val → String → List (List Bool) → Expr → List Expr → Val → E Val
  | 0,_,_,_,_,_,_ => throw conversionExhausted
  | n+1,g,k,p,m,bs,v => match v with
    | .node l j xs =>
      match arm k l p bs j xs.length with
      | some (b,bits) => do
        feed (call (eval n)) (dispatch n g k p m bs) (← eval n g b) (xs.zip bits)
      | none => .ok (.elim g k p m bs v)
    | v => .ok (.elim g k p m bs v)
end

/-- The normal form of a value below `d` open binders. -/
def readback : Nat → Nat → Val → E Expr
  | 0,_,_ => throw conversionExhausted
  | n+1,d,v => do
    let go := readback n d
    let shut := fun g t => do go (← eval n g t)
    let under := fun g t => do readback n (d+1) (← eval n (.level d::g) t)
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
        (← readback n (d+2) (← eval n (.level (d+1)::.level d::g) t))
    | .elim g k p m bs x =>
      return .elim k p (← shut g m) (← bs.mapM (shut g)) (← go x)
end Val

/-- The normal form, as `norm` computes it (`UK3.Compute.agrees`). The bound is
on the depth of the recursion, not on the number of steps. -/
def computeAt (n : Nat) (t : Expr) : E Expr := do Val.readback n 0 (← Val.eval n [] t)

/-- Every accepted term has a bound that is enough (`UK3.Compute.ends`). This
one is large enough not to matter in practice. -/
def limit : Nat := 1 <<< 40

abbrev compute := computeAt limit

end UK2
