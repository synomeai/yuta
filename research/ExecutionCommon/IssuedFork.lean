import Yuta.Kernel.Consumption

/-! One parallel frontier. The children run the ordinary bounded machine.
Do not speculate across split/dispatch. Preserve operand order at the join,
including the first error when two computations fail. -/
namespace Yuta.Admission.Fork
open Yuta.Term Yuta.Metatheory Yuta.Typing Surface.Machine

def fork (reverse : Bool) (f : Code → E Value) (x y : Code) : E Value × E Value :=
  if reverse then
    let l := Task.spawn (fun _ => f x)
    let r := f y
    (l.get,r)
  else
    let r := Task.spawn (fun _ => f y)
    let l := f x
    (l,r.get)

theorem fork_eq (rev f x y) : fork rev f x y = (f x,f y) := by
  cases rev <;> rfl

def fields (f : Code → E Value) (xs : List Code) : E (List Value) :=
  let tasks := xs.map fun c => Task.spawn (fun _ => f c)
  tasks.mapM Task.get

theorem fields_eq (f xs) : fields f xs = xs.mapM f := by
  unfold fields
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mapM_cons,ih]
    rfl

def parallelAt (rev : Bool) (fuel : Nat) (g : List Value) (c : Code) : E Value :=
  match fuel,c with
  | n+1, .pair b d x y => do
    let (vx,vy) := fork rev (evalAt n g) x y
    return .pair b d (← vx) (← vy)
  | n+1, .call x y => do
    let (vx,vy) := fork rev (evalAt n g) x y
    enter (evalAt n) (← vx) (← vy)
  | n+1, .node k j xs => do
    return .node k j (← fields (evalAt n g) xs)
  | _,_ => evalAt fuel g c

theorem parallel_eq (rev fuel g c) : parallelAt rev fuel g c = evalAt fuel g c := by
  cases fuel with
  | zero => rfl
  | succ n =>
    cases c <;> try rfl
    all_goals simp only [parallelAt,fork_eq,fields_eq,evalAt,evalWith]

end Yuta.Admission.Fork
