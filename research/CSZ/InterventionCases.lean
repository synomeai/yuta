import research.CSZ.Intervention
import research.RequirementCases

namespace InterventionCases
open Intervention Swap RequirementCases

-- Each joint choice carries its own proof candidate, including both mixed choices.
def select (x y : Bool) : List String :=
  [if x then "Impl.SaveRev" else "Impl.Save",
   if y then "Impl.ReadRev" else "Impl.Read",
   match x,y with
   | false,false => "Proof.Both"
   | true,true => "Proof.Rev"
   | false,true => "Proof.Mixed"
   | true,false => "Proof.MixedRev"]

def result (x y : Bool) := classify (select x y)
#eval [false,true].map fun x => [false,true].map fun y => result x y
#guard [false,true].all fun x => [false,true].all fun y =>
  result x y == (if x == y then "accepted" else "mismatch")

-- The abstract table above passes every local square but cannot be factored.
abbrev flip (a b : Bool) := a ≠ b
theorem localPass : Square (@Eq Bool) flip flip := by
  intro x y u v h _ l _ r
  exact l.trans (h.symm.trans r)
theorem noSplit :
    ¬ ∃ P Q : Bool → Prop, ∀ x y, x = y ↔ P x ∧ Q y := by
  rw [Requirement.independent]
  intro h
  exact Bool.false_ne_true (h false false true true rfl rfl)
theorem unreachable : ¬ Walk (@Eq Bool) flip flip false false true true := by
  have fixed (u v : Bool) (p : Walk (@Eq Bool) flip flip false false u v) :
      u = false ∧ v = false := by
    induction p with
    | start _ => exact ⟨rfl,rfl⟩
    | left _ _ h t => exact ⟨h.trans t.2,t.2⟩
    | right _ _ h t => exact ⟨t.1,h.symm.trans t.1⟩
  intro h
  exact Bool.false_ne_true (fixed _ _ h).1.symm

abbrev allow (a b : Bool) := a = false ∨ b = false
theorem incomplete : ¬ Square allow flip flip := by
  intro h
  exact (by decide : ¬ allow true true)
    (h false false true true (by decide) (by decide) (by decide) (by decide) (by decide))

def bump (k : Nat) (x : Nat) := x+k
theorem shared (x : Nat) :
    bump 2 (bump 1 x) = bump 1 (bump 2 x) ∧ bump 1 x ≠ x ∧ bump 2 x ≠ x := by
  unfold bump
  omega

theorem recoverLatent (b : Bool) :
    Machine.trace Mixed.model (Mixed.init b) [.edit,.run] = b := by cases b <;> rfl
#print axioms noSplit
#print axioms unreachable
end InterventionCases

namespace InterventionCases.Four
open Intervention.Machine Intervention.Mixed.Act
inductive Q | a | b | c | d deriving DecidableEq
open Q
def machine : Model Q Intervention.Mixed.Act Bool where
  read x := x == d
  next x i := match x,i with
    | b,edit => c
    | c,run => d
    | _,_ => x
theorem alone (i : Intervention.Mixed.Act) (n : Nat) :
    trace machine a (List.replicate n i) = trace machine b (List.replicate n i) := by
  have rep (x : Q) (m : Nat) (e : machine.next x i = x) :
      (List.replicate m i).foldl machine.next x = x := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,List.foldl_cons,e,ih]
  unfold trace
  rw [rep a n (by cases i <;> rfl)]
  cases i with
  | run => rw [rep b n rfl]; rfl
  | edit =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.replicate_succ,List.foldl_cons]
      change machine.read a = machine.read ((List.replicate n edit).foldl machine.next c)
      rw [rep c n rfl]; rfl
theorem notSame : ¬ Eqv machine a b := by
  intro e
  have t := congrFun e [edit,run]
  contradiction
end InterventionCases.Four
