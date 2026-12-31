import Init

/-! A receiver with two linear slots, each standing for one external resource.
Which resource a slot gets is decided at deployment, not by the program. -/
namespace Yuta.ProjectChecking.Allocation

abbrev Resource := Nat × Nat

inductive Problem where
  | missing (slot : Fin 2)
  | collision
  deriving Repr, DecidableEq

-- Both slots must be allocated, to different resources.
def check (alloc : Fin 2 → Option Resource) : Except Problem Unit := do
  let some a := alloc 0 | throw (.missing 0)
  let some b := alloc 1 | throw (.missing 1)
  if a = b then throw .collision

def distinct (i : Fin 2) : Option Resource := some (0,i)
def shared (_ : Fin 2) : Option Resource := some (0,0)

#guard (check distinct).isOk
#guard (check fun i => some (i,0)).isOk
#guard check shared matches .error .collision
#guard check (fun _ => none) matches .error (.missing 0)
end Yuta.ProjectChecking.Allocation
