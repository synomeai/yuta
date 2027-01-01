import Yuta.Kernel_ProgramMachine
import Yuta.Kernel_ProjectSignature
import Yuta.Kernel_EnvironmentNormalization
import Yuta.Kernel_ResourceReduction

namespace Yuta.ProgramEvaluation
open Yuta.Term Yuta.Observation

-- A program is fixed before the first argument is read. The generator sees
-- declarations and a function, never a concrete application.
structure Program (p : Yuta.ProjectChecking.Project) where
  op : Yuta.ProjectChecking.Definition p.env
  publicOp : p.exports.find? (·.name == op.name) = some op
  fuel : Nat
  code : Code
  generated : compile p.env fuel (expanded p.env op.term) = .ok code

def prepare (p : Yuta.ProjectChecking.Project) (name : String) (fuel := 512) : E (Program p) :=
  match h : p.exports.find? (·.name == name) with
  | none => .error s!"unknown function {name}"
  | some op =>
    have eq := List.find?_some h
    have pub : p.exports.find? (·.name == op.name) = some op := by
      rw [show op.name = name from eq_of_beq eq]; exact h
    match gen : compile p.env fuel (expanded p.env op.term) with
    | .error e => .error e
    | .ok c => .ok ⟨op,pub,fuel,c,gen⟩

variable {p : Yuta.ProjectChecking.Project}

def Program.source (a : Program p) (x : Expr) :=
  Expr.app (.global a.op.name) x

def Program.target (a : Program p) := a.op.output

-- No source interpreter or fallback in the VM path.
def Program.execute (a : Program p) (x : Expr) (fuel : Nat) : E View := do
  unless Yuta.ProjectChecking.inputTree 512 x do throw "expected a closed constructor tree"
  Request.check ⟨[],a.target⟩ p.env (a.source x)
  run a.code fuel (← payload p.env 256 x)

-- Translation validation runs after execution and can only reject a result.
-- Equality includes family identity and all descendants.
mutual
private def equal : View → View → Bool
  | .node a i xs,.node b j ys => a == b && i == j && equalList xs ys
  | .pair xs,.pair ys => equalList xs ys
  | _,_ => false
private def equalList : List View → List View → Bool
  | [],[] => true
  | x::xs,y::ys => equal x y && equalList xs ys
  | _,_ => false
end

private theorem equal_iff (x y : View) : equal x y = true ↔ x = y := by
  induction x using View.rec
    (motive_2 := fun xs => ∀ ys, equalList xs ys = true ↔ xs = ys) generalizing y with
  | nil | cons => rename_i ys; cases ys <;> simp_all [equalList]
  | _ => cases y <;> simp_all [equal,and_assoc]

local instance : DecidableEq View := fun x y => decidable_of_iff (equal x y = true) (equal_iff x y)

structure Evidence (a : Program p) (x : Expr) (fuel depth : Nat) where
  value : View
  machine : a.execute x fuel = .ok value
  logical : observe p.env a.target (a.source x) depth = .ok value

def Program.validate (a : Program p) (x : Expr) (fuel depth : Nat) :
    E (Evidence a x fuel depth) :=
  match h : a.execute x fuel with
  | .error msg => .error msg
  | .ok v =>
    match l : observe p.env a.target (a.source x) depth with
    | .error msg => .error msg
    | .ok w =>
      if e : v = w then .ok ⟨v,h,e.symm ▸ l⟩
      else .error "VM and kernel disagree"

theorem Evidence.agreement {a : Program p} {x m n} (e : Evidence a x m n) :
    a.execute x m = observe p.env a.target (a.source x) n := e.machine.trans e.logical.symm

/-- What a caller receives: the machine's value, only if the kernel shows the same. -/
def Program.invoke (a : Program p) (x : Expr) (fuel := 2048) (depth := 512) : E View := do
  return (← a.validate x fuel depth).value

theorem Program.invoke_success (a : Program p) {x : Expr} {v : View} {fuel depth : Nat}
    (h : a.invoke x fuel depth = .ok v) :
    a.execute x fuel = .ok v ∧ observe p.env a.target (a.source x) depth = .ok v := by
  simp only [invoke, Bind.bind, Except.bind] at h
  cases hv : a.validate x fuel depth with
  | error e => simp [hv] at h
  | ok w => rw [hv] at h; cases h; exact ⟨w.machine,w.logical⟩

#print axioms Program.invoke_success
#print axioms Evidence.agreement
end Yuta.ProgramEvaluation
