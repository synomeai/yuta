import YutaB5
import Tests.Dialog
namespace Yuta.B5.Tests
open K11.H K11.H.Dialog K11.H.Boundary
open K11.H.Dialog.Tests (sample builtRoute)

theorem realChange :
    run (echo true) sample () = ([1,2],some (.ok 1,())) ∧
    run Live.changed sample () = ([1,3],some (.ok 1,())) := by
  rw [builtRoute]; exact Live.bad
theorem realRebuild : Learn.readTree 3 (Learn.sample sample) = some route := by
  rw [builtRoute]; exact Learn.restored route
#guard (Learn.readTree 2 (Learn.sample sample)).isNone
#guard (Learn.readTree 3 (Learn.sample sample)).any checkRoute

def bools := [true,false]
def answers := [none,some true,some false]
def host (a b : Option Bool) : B5.Boundary.Plain Nat Nat :=
  fun n _ => (if n == 0 then a else b,n+1)
def trial (v u : Bool) (a b : Option Bool) : Bool := Id.run do
  let w := host a b
  let pack := fun (s : Nat) (_ : Nat) => Live.send (if s == 0 then v else u)
  let machine := B5.Boundary.encoded (A := fun _ => Live.Packet) w pack
  let task := adapt (A := fun _ => Live.Packet) (fun _ => Live.pinned) sample
  let t : Ticket := ⟨42,1⟩
  let msgs := replies machine task 0 t
  let expected := a.bind (fun _ => b.map (fun z => Exit.ok (if z then 1 else 0)))
  let cmds := match a with
    | none => [1]
    | some bit => [1,if bit then 2 else 3]
  let stale : Message (fun _ : Nat => Live.Packet) := ⟨⟨42,0⟩,1,none⟩
  let badOp : Message (fun _ : Nat => Live.Packet) := ⟨t,99,none⟩
  let check (m : List (Message (fun _ : Nat => Live.Packet))) : Bool :=
    let r := deliver (advance t 73 task) m
    r.1.slot.isNone && r.2 == [(expected,73)]
  return msgs.map (·.op) == cmds && check msgs && check (stale :: badOp :: msgs.flatMap (fun m => [m,m]))
def outcomes := bools.flatMap fun v => bools.flatMap fun u =>
  answers.flatMap fun a => answers.map fun b => trial v u a b
#eval (outcomes.length,outcomes.count true)
#guard outcomes.length == 36 && outcomes.all id

open Live
def events : List Event := [.issue 0 none,.issue 0 (some true),.issue 0 (some false),
  .issue 1 none,.issue 1 (some true),.issue 1 (some false),.update true,.update false,.finish 0,.finish 1]
def words : Nat → List (List Event)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun xs => events.map fun e => e :: xs
def batch (n : Nat) :=
  let xs := words n
  let ref := fun x => schedule (fun _ => id) (fun _ => id) x false (fun _ => none)
  let compare := fun d x => schedule send d x false (fun _ => none) != ref x
  (xs.length, (xs.filter (compare pin)).length, (xs.filter (compare now)).length)
#eval (List.range 5).map batch
#guard (List.range 5).all (fun n => (batch n).2.1 == 0)
#print axioms realChange
end Yuta.B5.Tests
