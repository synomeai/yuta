import Yuta.Kernel_Idle
import Yuta.Kernel_Families

/-! Parameters passed again to a motive or branch. Accumulate the lifts
from the outside, both for the function type and for the abstraction. -/
namespace Yuta.Typing
open Yuta.Term
open YutaUsage (Calls)

namespace Prefix

inductive Form where
  | pi (c : Calls)
  | lam (c : Calls)

def Form.bind : Form → Expr → Expr → Expr
  | .pi c => .pi c .index
  | .lam c => .lam c .index

/-- The inner lift has already made room for the first a binders. -/
theorem liftUnder (a b : Nat) (t : Expr) :
    mapVars (Yuta.Metatheory.shift b) a (lift a t) = lift (a+b) t := by
  have h : ∀ d i, mapVars (Yuta.Metatheory.shift b) (d+a) (Yuta.Metatheory.shift a d i) = Yuta.Metatheory.shift (a+b) d i := by
    intro d i
    simp [Yuta.Metatheory.shift,mapVars,show ¬ i+a+d < d+a by omega] <;> omega
  have e := Yuta.Metatheory.fusion _ _ _ a h t 0
  rw [Nat.zero_add] at e
  exact e

theorem bindLift (f : Form) (i : Nat) (a t : Expr) :
    f.bind (lift i a) (lift (i+1) t) = lift i (f.bind a (lift 1 t)) := by
  have h : mapVars (Yuta.Metatheory.shift i) 1 (lift 1 t) = lift (i+1) t := by
    rw [liftUnder,Nat.add_comm 1]
  rw [← h]
  cases f <;> simp only [Form.bind,lift,mapVars] <;> rfl

variable {α : Type}

def original (f : Form) (A : α → Expr) (xs : List α) (t : Expr) :=
  xs.foldr (fun x u => f.bind (A x) (lift 1 u)) t

@[inline] def up (i : Nat) (t : Expr) := if i == 0 then t else lift i t

theorem up_eq (i t) : up i t = lift i t := by
  unfold up; split
  · rename_i h; rw [eq_of_beq h,Yuta.Metatheory.lift_zero]
  · rfl

def build (f : Form) (A : α → Expr) (i : Nat) : List α → Expr → Expr
  | [],t => up i t
  | x::xs,t => f.bind (up i (A x)) (build f A (i+1) xs t)

theorem build_eq (f A i) (xs : List α) (t : Expr) :
    build f A i xs t = lift i (original f A xs t) := by
  induction xs generalizing i with
  | nil => exact up_eq i t
  | cons x xs ih =>
    rw [build,up_eq,ih,bindLift]
    rfl

theorem build_zero (f A) (xs : List α) (t : Expr) :
    build f A 0 xs t = original f A xs t := by rw [build_eq,Yuta.Metatheory.lift_zero]

/-- The annotations after substitution. Stop at the shorter list. -/
def annotations (seen : List Expr) : List Expr → List Expr → List Expr
  | P::Ps,p::ps => subst seen P :: annotations (p::seen) Ps ps
  | _,_ => []

theorem annotations_length (seen Ps ps) :
    (annotations seen Ps ps).length = min Ps.length ps.length := by
  induction Ps generalizing seen ps <;> cases ps <;> simp [annotations, *] <;> omega

theorem original_given (c seen Ps ps t) :
    original (.pi c) id (annotations seen Ps ps) t = given c seen Ps ps t := by
  induction Ps generalizing seen ps with
  | nil => rfl
  | cons P Ps ih =>
    cases ps with
    | nil => rfl
    | cons p ps => rw [given,← ih]; rfl

/-- Fuse annotation production with the left-to-right walk. -/
def go (c : Calls) (i : Nat) (seen : List Expr) : List Expr → List Expr → Expr → Expr
  | P::Ps,p::ps,t => .pi c .index (up i (subst seen P)) (go c (i+1) (p::seen) Ps ps t)
  | _,_,t => up i t

theorem go_eq (c i seen Ps ps t) :
    go c i seen Ps ps t = build (.pi c) id i (annotations seen Ps ps) t := by
  induction Ps generalizing i seen ps with
  | nil => rfl
  | cons P Ps ih =>
    cases ps with
    | nil => rfl
    | cons p ps => rw [go,ih]; rfl

end Prefix

def givenFast (c : Calls) := Prefix.go c 0

@[csimp] theorem given_eq : @given = @givenFast := by
  funext c seen Ps ps t
  unfold givenFast
  rw [Prefix.go_eq,Prefix.build_zero,Prefix.original_given]

end Yuta.Typing
