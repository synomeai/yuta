import YutaB6
import Tests.Dialog
namespace Yuta.B6.Tests
open K11.H K11.H.Boundary Check Online
def task : Task (fun _ : Nat => Bool) Dialog.Exit :=
  adapt (fun _ => id) Dialog.Tests.sample
theorem real : cut embed 3 task = mark task := by
  apply finite
  unfold task
  rw [Dialog.Tests.builtRoute]
  apply Fits.ask
  intro b
  apply Fits.ask
  intro a
  exact .done _ _

def world (first last : Bool) : WorldD (fun _ : Nat => Bool) Nat :=
  fun n _ => (some (if n == 0 then first else last),n+1)
def bits := [false,true]
#guard bits.all fun a => bits.all fun b =>
  let w := world a b
  eval w (cut embed 3 task) 0 == (some (some (.ok (if b then 1 else 0))),2) &&
  eval w (cut embed 2 task) 0 == (some none,2)

def pairs := bits.flatMap fun a => bits.map fun b => (a,b)
def instrs : List (Instr Bool Bool) :=
  [.stop false,.stop true] ++ [0,1].flatMap fun c =>
    pairs.map fun (y,n) => .ask c y n
def machines := instrs.flatMap fun a => instrs.map fun b =>
  Check.compile (fun i : Bool => if i then a else b)
-- A separate depth-first comparison, with no memoisation or relation table.
def dfs (p q : CPU Bool Bool) : Nat → Bool → Bool → Bool
  | 0,_,_ => true
  | n+1,s,t => match p s,q t with
    | .ret a,.ret b => a == b
    | .req a k,.req b l => a == b && dfs p q n (k true) (l true) &&
        dfs p q n (k false) (l false)
    | _,_ => false

def verifyAll : Bool := machines.all fun p => machines.all fun q =>
  let rel := prune p q pairs 4
  pairs.all fun (s,t) => rel.contains (s,t) == dfs p q 5 s t
#eval (machines.length,verifyAll)
#guard machines.length == 100 && verifyAll

-- Two versions of a polling service use different state identifiers.
abbrev PC := Fin 5
def service : CPU Bool PC := Check.compile fun pc =>
  match pc with
  | 0 => .ask 7 1 0
  | 1 => .stop true
  | 2 => .ask 7 3 2
  | 3 => .stop true
  | 4 => .ask 7 4 1
def states : List PC := [0,1,2,3,4]
def table := states.flatMap fun a => states.map fun b => (a,b)
def upgrade : Input PC := .patch 0 (fun i => if i == 0 then 2 else i)
def wrong : Input PC := .patch 0 (fun i => if i == 0 then 4 else i)
def initial : Pool PC Nat := fun i => if i < 2 then some (0,0,70+i) else none
def actions : List (Input PC) :=
  [upgrade,.answer ⟨0,0⟩ 7 (some false),.answer ⟨0,0⟩ 7 (some true),
   .answer ⟨0,1⟩ 7 (some true),.answer ⟨1,0⟩ 7 none,.answer ⟨0,0⟩ 8 none]
def traces : Nat → List (List (Input PC))
  | 0 => [[]]
  | n+1 => (traces n).flatMap fun xs => actions.map fun a => a::xs
def outputs (xs : List (Input PC)) := (play service xs initial).2
#guard pass service states table upgrade && !pass service states table wrong
#guard outputs actions == [(some true,70),(none,71)]
#guard outputs [wrong,.answer ⟨0,0⟩ 7 (some true)] != outputs [.answer ⟨0,0⟩ 7 (some true)]
def stats (n : Nat) :=
  let ts := traces n
  (ts.length,(ts.filter fun xs => outputs xs != outputs (skip xs)).length,
    (ts.filter fun xs => outputs (wrong::xs) != outputs (skip xs)).length)
#eval (List.range 6).map stats
#guard (List.range 6).all fun n => (stats n).2.1 == 0
theorem certifiedLive (xs : List (Input PC)) (h : xs.all (pass service states table) = true) :
    outputs xs = outputs (skip xs) :=
  (verified service states table (by decide) (by decide) xs initial h).2

open K11.H.Authority
def ticket : Ticket := ⟨0,0⟩
def pending (n : Nat) := Upgrade.wait service 7 (fun b => if b then 1 else 0) 70 n
#guard ((gate ⟨ticket,.stopping⟩ ⟨ticket,some (pending 2)⟩ ⟨ticket,7,none⟩).isNone)
#guard ((gate ⟨ticket,.revoked⟩ ⟨ticket,some (pending 2)⟩ ⟨ticket,7,none⟩).isSome)
#print axioms real
#print axioms certifiedLive
end Yuta.B6.Tests

namespace Yuta.B6.Tests
open Online
def yes : Nat → Nat → List (Input PC)
  | 0,_ => []
  | n+1,g => .answer ⟨0,g⟩ 7 (some true) :: yes n (g+1)
theorem stalls (n g : Nat) (h : Pool PC Nat) (pending : h 0 = some (g,4,70)) :
    (play service (yes n g) h).2 = [] ∧ (play service (yes n g) h).1 0 = some (g+n,4,70) := by
  induction n generalizing g h with
  | zero => exact ⟨rfl,pending⟩
  | succ n ih =>
    have e : respond service (h 0) g 7 (some true) = (some (g+1,4,70),[]) := by
      rw [pending]
      simp [respond,service,Check.compile,beginAt]
    have r := ih (g+1) (setAt h 0 (some (g+1,4,70))) (by simp [setAt])
    change ((respond service (h 0) g 7 (some true)).2 ++
      (play service (yes n (g+1)) (setAt h 0 (respond service (h 0) g 7 (some true)).1)).2 = []) ∧
      (play service (yes n (g+1)) (setAt h 0 (respond service (h 0) g 7 (some true)).1)).1 0 =
      some (g+(n+1),4,70)
    rw [e,show g+(n+1) = g+1+n by omega]
    exact r
theorem progressLost (n : Nat) :
    outputs (yes (n+1) 0) = [(some true,70)] ∧ outputs (wrong :: yes (n+1) 0) = [] := by
  have closed (k g : Nat) (h : Pool PC Nat) (e : h 0 = none) : (play service (yes k g) h).2 = [] := by
    induction k generalizing g h with
    | zero => rfl
    | succ k ih =>
      simp only [yes,play,e,respond,List.nil_append]
      exact ih _ _ (by simp [setAt])
  constructor
  · change [(some true,70)] ++ (play service (yes n 1) (setAt initial 0 none)).2 = _
    rw [closed _ _ _ (by simp [setAt])]; rfl
  · exact (stalls _ 0 (setAt initial 0 (some (0,4,70))) (by simp [setAt])).1
end Yuta.B6.Tests
#print axioms Yuta.B6.Tests.progressLost
