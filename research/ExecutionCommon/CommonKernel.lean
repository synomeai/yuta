import Yuta.Kernel.Compute

/-! Shared introduction and elimination rules for NbE and the arena.
The view contains only the information needed to open a value. -/
namespace CommonStep
open YutaUsage (Grant)

inductive Head (X B : Type) where
  | fn (m : Grant) (body : B) (captures : List X)
  | pair (fields : List X)
  | node (family : String) (tag : Nat) (fields : List X)
  | other

inductive Use (X B A R : Type) where
  | app (keep : Grant → Bool) (take : Grant → Option (X × List X))
      (rest : List X) (enter : B → List X → R)
  | split (rest : List X) (enter : List X → R)
  | elim (arms : List A) (rest : List X) (enter : String → Nat → Option A → List X → R)

@[inline] def reduce {X B A R} (h : Head X B) (u : Use X B A R) (stuck : Unit → R) : R :=
  match u,h with
  | .app keep take rest enter,.fn m body env =>
    if keep m then
      match take m with
      | some (v,tail) => enter body (v :: (env ++ tail))
      | none => stuck ()
    else enter body (env ++ rest)
  | .split tail enter,.pair fs => enter (fs ++ tail)
  | .elim arms tail enter,.node k j fs => enter k j arms[j]? (fs ++ tail)
  | _,_ => stuck ()

-- Constructors are indexed by the kind of information passed to them.
-- In particular, a pair always has two inputs before projection.
inductive Intro (X B P : Type) where
  | lam (m : Grant) (b : B) (env : List X)
  | pack (s : P) (x y : X)
  | intro (k : String) (j : Nat) (xs : List X)

-- A pair may need two distinct fields (NbE) or a compact prefix (stack).
-- Captures and constructor arguments use the very same sequence operation.
@[inline] def introduce {X B P L D R : Type}
    (many : List X → L) (two : X → X → D)
    (fn : Grant → B → L → R) (pair : P → D → R) (node : String → Nat → L → R) :
    Intro X B P → R
  | .lam m b g => fn m b (many g)
  | .pack s x y => pair s (two x y)
  | .intro k j xs => node k j (many xs)

-- What an eliminator can see, independently of the storage representation.
def expose {X B P Y C : Type} (fields : List X → List Y) (two : X → X → List Y)
    (code : B → C) : Intro X B P → Head Y C :=
  introduce fields two (fun m b => .fn m (code b)) (fun _ => .pair) Head.node

namespace Kernel
open Yuta.Term
abbrev Inputs := Intro Val (YutaUsage.Calls × Expr × Expr) Val

@[inline] def make : Inputs → Val :=
  introduce id Prod.mk (fun m (k,a,t) g => .fn g k m a t)
    (fun s (x,y) => .pair s x y) Val.node

def view : Val → Head Val Expr
  | .fn g _ m _ t => .fn m t g
  | .pair _ x y => .pair [y,x]
  | .node k j xs => .node k j xs
  | _ => .other

theorem view_make (i : Inputs) :
    view (make i) = expose id (fun x y => [y,x]) (fun b => b.2.2) i := by
  cases i <;> rfl

abbrev Ev (M : Type → Type) := List Val → Expr → M Val
abbrev Br (M : Type → Type) := List Val → String → List (List Bool) → Expr → List Expr → Val → M Val

section
variable {M : Type → Type} [Monad M]

def call (ev : Ev M) (f x : Val) : M Val :=
  reduce (A := Expr) (view f) (.app (fun _ => true) (fun _ => some (x,[])) [] (fun t g => ev g t))
    fun _ => pure (.app f x)

-- Thunks keep the second operand dormant until the first request succeeds.
@[inline] def application (ev : Ev M) (f : M Val) (x : Unit → M Val) : M Val := do
  call ev (← f) (← x ())

@[inline] def pair (a : M Val) (x y : Unit → M Val) : M Val := do
  return make (.pack (← a) (← x ()) (← y ()))

@[inline] def openPair (g : List Val) (body : List Val → M Val)
    (stuck : Val → M Val) (v : Val) : M Val :=
  reduce (A := Expr) (view v) (.split g body) fun _ => stuck v

def unpack (ev : Ev M) (g : List Val) (m t : Expr) (v : Val) : M Val :=
  openPair g (fun env => ev env t) (fun w => pure (.split w g m t)) v

def layer (ev : Ev M) (br : Br M) (g : List Val) (t : Expr) : M Val :=
  match t with
  | .lam k m a b => pure (make (.lam m (k,a,b) g))
  | .pack s x y => pair (ev g s) (fun _ => ev g x) (fun _ => ev g y)
  | .intro k j xs => do return make (.intro k j (← xs.mapM (ev g)))
  | .app f x => application ev (ev g f) (fun _ => ev g x)
  | .split x m b => do unpack ev g m b (← ev g x)
  | _ => Val.evalLayer ev br g t

def branch (ev : Ev M) (br : Br M) : Br M := fun g k p m bs v =>
  let wait : Unit → M Val := fun (_ : Unit) => pure (.elim g k p m bs v : Val)
  reduce (view v) (.elim bs [] fun l j b xs =>
    let selected := if k = l then
      match p[j]?,b with
      | some bits,some t => if bits.length = xs.length then some (t,bits) else none
      | _,_ => none
    else none
    match selected with
    | some (t,bits) => Eval.applyArm (ev g) (Val.strictFields (call ev) (br g k p m bs)) t xs bits
    | none => wait ()) wait

theorem call_eq (ev : Ev M) : call ev = Val.call ev := by
  funext f x
  cases f <;> simp [call,view,reduce,Val.call]

theorem layer_eq (ev : Ev M) (br : Br M) : layer ev br = Val.evalLayer ev br := by
  funext g t
  have split_eq (m b : Expr) : unpack ev g m b = fun v => match v with
      | .pair _ x y => ev (y::x::g) b
      | v => pure (.split v g m b) := by
    funext v
    cases v <;> rfl
  cases t <;> first | rfl | (simp only [layer,application,call_eq,split_eq]; rfl)

theorem branch_eq (ev : Ev M) (br : Br M) : branch ev br = Val.dispatchLayer ev br := by
  funext g k p m bs v
  cases v <;> try rfl
  case node l j xs =>
    cases hb : bs[j]? <;> cases hp : p[j]? <;>
      simp only [branch,view,reduce,List.append_nil,call_eq,Val.dispatchLayer,Val.arm,Eval.select,hb,hp] <;> rfl

end

mutual
def eval : Nat → Ev E
  | 0 => fun _ _ => throw conversionExhausted
  | n+1 => layer (eval n) (dispatch n)
def dispatch : Nat → Br E
  | 0 => fun _ _ _ _ _ _ => throw conversionExhausted
  | n+1 => branch (eval n) (dispatch n)
end

theorem both (n : Nat) : eval n = Val.eval n ∧ dispatch n = Val.dispatch n := by
  induction n with
  | zero => constructor <;> funext <;> simp [eval,dispatch,Val.eval,Val.dispatch]
  | succ n ih =>
    constructor
    · funext g t
      rw [eval,ih.1,ih.2,layer_eq,Val.eval]
    · funext g k p m bs v
      rw [dispatch,ih.1,ih.2,branch_eq,Val.dispatch]

def read : Nat → Nat → Val → E Expr
  | 0,_,_ => throw conversionExhausted
  | n+1,d,v => Val.readLayer (eval n) (read n) d v

theorem read_eq (n : Nat) : read n = Val.readback n := by
  induction n with
  | zero => funext d v; rw [read,Val.readback]
  | succ n ih => funext d v; rw [read,Val.readback,(both n).1,ih]

def compute (n : Nat) (t : Expr) : E Expr := do read n 0 (← eval n [] t)
theorem compute_eq (n : Nat) (t : Expr) : compute n t = Yuta.Term.computeAt n t := by
  unfold compute Yuta.Term.computeAt
  rw [read_eq,(both n).1]
end Kernel

end CommonStep
