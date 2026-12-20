import research.Index

namespace Yuta.Pilot.Index.Cost
open Checker Examples R4

-- Count successful reduce calls in the head-comparison phase alone.
-- Do not charge typing, structural equality or cache access as beta steps.
def walk (fuel : Nat) (a : Expr) : Option (Nat × Expr) :=
  match reduce a with
  | none => some (0,a)
  | some v => match fuel with
    | 0 => none
    | k+1 => (walk k v.val).map fun (m,z) => (m+1,z)

def count (fuel : Nat) (x y : Code) : Option Nat := do
  let a := raw x
  let b := raw y
  guard (Index.compare fuel outerWF x y).isOk
  if a = b then return 0
  let (p,l) ← walk fuel a
  let (q,r) ← walk fuel b
  guard (l = r)
  return p+q

def repeatCost (depth repeats : Nat) : Option (Nat × Nat) := do
  let x := (List.range depth).foldl (fun a _ =>
    Code.app (.lam .unrestricted live .nat (.var 0)) a) (Code.var 0)
  let y := Code.var 0
  let fuel := depth+1
  let mut direct := 0
  for _ in [:repeats] do
    direct := direct + (← count fuel x y)
  -- One checked choice of a representative in this fixed context.
  guard (choose fuel outerWF x y).isOk
  let mut prepared ← count fuel x y
  for _ in [:repeats] do
    prepared := prepared + (← count fuel y y)
  return (direct,prepared)

#guard repeatCost 0 64 == some (0,0)
#guard repeatCost 8 64 == some (512,8)
#guard repeatCost 32 64 == some (2048,32)
#guard repeatCost 128 64 == some (8192,128)

end Yuta.Pilot.Index.Cost
