import Yuta.Kernel.UK2.Compute

namespace UK2
open YutaUsage (D Mode Fits)
def lin := Mode.pass .linear

-- Types are scoped over the preceding bindings. A telescope is supplied
-- oldest first; the local context stores its reverse.
structure Binder where
  mode : Mode
  ty : Expr
  deriving BEq, Repr

abbrev Ctx := List Binder
abbrev Uses := Nat → D
structure Info where
  ty : Expr
  use : Uses := fun _ => 0

def Binder.index (a : Expr) : Binder := ⟨.index,a⟩
def Binder.scale (b : Binder) (u : D) := b.mode.weight * u
def Binder.close (b : Binder) (active : Bool) (u : D) : E Unit := do
  if active then unless Fits b.mode u do throw "binder usage"

-- Only previously checked transparent data may participate. An erased
-- field still holds a logical resource; an index grants no permission.
def shareShape (data : List String) : Expr → Bool
  | .univ _ | .pi .many .. => true
  | .fam id _ => data.contains id
  | .sigma b c a e =>
    (b == .index || shareShape data a) && (c == .index || shareShape data e)
  | _ => false

def Binder.validate (b : Binder) (data : List String) : E Unit := do
  if b.mode == .pass .reuse || b.mode == .pass .ghostReuse then
    unless shareShape data (← compute b.ty) do throw "sharing requires evidence"

def same (a b : Expr) : E Unit := do
  unless (← compute a) == (← compute b) do throw s!"type mismatch: {repr a} vs {repr b}"

-- Application, pair introduction and constructor introduction all use this
-- rule. Even an index with zero resource cost must pass the type check.
def checkArgsFrom (check : Bool → Expr → E Info) (active : Bool) :
    List Expr → List Binder → List Expr → E Uses
  | _,[],[] => return fun _ => 0
  | seen,b::bs,x::xs => do
    let p ← check (active && b.mode.consumes) x
    same p.ty (subst seen b.ty)
    let rest ← checkArgsFrom check active (x::seen) bs xs
    return fun i => b.scale (p.use i) + rest i
  | _,_,_ => throw "arity"

def checkArgs (check : Bool → Expr → E Info) (active : Bool) :=
  checkArgsFrom check active []

-- What is left of a field once a recursive result was made from it: a field
-- that may be used many times stays as it is, any other is now an index.
def keep (b : Mode) : Mode := if YutaUsage.unrestricted b then b else .index

-- A kept field is passed once with its contract. Descent gives a result under
-- the original contract, and what is left of the field.
def Binder.descend (b : Binder) (ih : Expr) : Ctx :=
  [⟨b.mode,ih⟩,⟨keep b.mode,b.ty⟩]

theorem keepConsumes {b : Mode} (h : (keep b).consumes = true) : b.consumes = true := by
  cases b with
  | index | copied => exact h
  | pass _ => rfl

-- Passing the field to both costs what passing it to the result costs.
theorem keepDemand (b : Mode) (x : D) : (keep b).weight * x + b.weight * x = b.weight * x := by
  apply YutaUsage.Grade.ext
  intro i
  change (keep b).weight.get i * x.get i + b.weight.get i * x.get i = b.weight.get i * x.get i
  generalize x.get i = q
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> cases b with
  | index | copied => cases q <;> rfl
  | pass p => cases p <;> cases q <;> rfl

theorem splitDemand (b : Binder) (ih : Expr) :
    (b.descend ih).map Binder.mode = [b.mode,keep b.mode] := rfl

theorem erasedNoRuntime (b : Binder) (h : b.mode.live = false) (u : D) :
    (b.scale u).get 1 = 0 := by
  obtain ⟨m,a⟩ := b
  cases m with
  | index | copied => rfl
  | pass p => cases p <;> first | rfl | contradiction

-- This concerns runtime demand in the checker, not VM equivalence.
theorem noRuntimeFrom (check : Bool → Expr → E Info) (active : Bool)
    (seen : List Expr) (bs : List Binder) (xs : List Expr) (u : Uses)
    (silent : ∀ b ∈ bs, b.mode.live = false)
    (ok : checkArgsFrom check active seen bs xs = .ok u) (i : Nat) :
    (u i).get 1 = 0 := by
  induction bs generalizing seen xs u with
  | nil =>
    cases xs <;> simp [checkArgsFrom] at ok
    cases ok
    rfl
  | cons b bs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [checkArgsFrom, Except.bind, Bind.bind] at ok
      cases hp : check (active && b.mode.consumes) x with
      | error => simp [hp] at ok
      | ok p =>
        cases he : same p.ty (subst seen b.ty) with
        | error => simp [hp,he] at ok
        | ok eq =>
          cases hr : checkArgsFrom check active (x::seen) bs xs with
          | error => simp [hp,he,hr] at ok
          | ok rest =>
            simp [hp,he,hr] at ok
            cases ok
            have h := ih (x::seen) xs rest (fun t ht => silent t (by simp [ht])) hr
            change (b.scale (p.use i)).get 1 + (rest i).get 1 = 0
            rw [erasedNoRuntime b (silent b (by simp)),h]
            rfl

-- Budget for a captured variable with demand one per invocation.
def descentCost (modes : List Mode) (channel : Fin 2) :=
  (modes.map fun m => YutaUsage.rank (m.weight.get channel)).sum

theorem erasedDescent :
    descentCost [.pass .erased] 0 = 1 ∧ descentCost [.pass .erased] 1 = 0 := by decide

theorem linearDescent (n : Nat) (c : Fin 2) :
    descentCost (List.replicate n lin) c = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold descentCost at *
    rw [List.replicate_succ,List.map_cons,List.sum_cons,ih,Nat.add_comm]
    rfl
end UK2

namespace UK2
open YutaUsage (Mode D Fits)
-- Sharing the result cannot hide its capture of a single-use resource,
-- even if the *runtime* charge of the entire result is zero.
theorem noLinearCapture (useMode resource : Mode) (u : D)
    (many : useMode = .pass .reuse ∨ useMode = .pass .ghostReuse)
    (one : resource = lin ∨ resource = .pass .erased) (used : u.get 0 ≠ 0) :
    ¬ Fits resource (useMode.weight * u) := by
  intro h
  have high := (h 0).2
  have mult : useMode.weight.get 0 = .many := by rcases many with rfl|rfl <;> rfl
  have bound : resource.weight.get 0 = 1 := by rcases one with rfl|rfl <;> rfl
  change YutaUsage.rank (useMode.weight.get 0 * u.get 0) ≤ _ at high
  rw [mult,bound] at high
  generalize u.get 0 = q at high used
  cases q <;> first | contradiction | exact (by decide : ¬ _) high

theorem erasedAloneInsufficient :
    (Mode.pass .ghostReuse).live = (Mode.pass .erased).live ∧
    Fits (.pass .ghostReuse) 0 ∧ ¬ Fits (.pass .erased) 0 := by decide
end UK2
