import Candidate

open Yuta Yuta.Pilot Yuta.Pilot.Checker

namespace Cost
def live : Binder := ⟨.exist,.unrestricted,{}⟩
def lin : Binder := ⟨.exist,.linear,{}⟩

def nested (n : Nat) : Code :=
  (List.range n).foldl (fun e _ => .lam .unrestricted live .nat e) (.var (n-1))

def linear (n : Nat) (reverse : Bool) : Code :=
  let xs := List.range n
  let ty := xs.foldl (fun t _ => Code.pi .linear lin .nat t) .nat
  let args := if reverse then xs.reverse else xs
  let body := args.foldl (fun t i => Code.app t (.var i)) (.var n)
  .lam .unrestricted lin ty (xs.foldl (fun e _ => .lam .linear lin .nat e) body)

def batch (n : Nat) : Code :=
  (List.range n).foldl (fun e _ => .app (.lam .unrestricted live .nat (.var 0)) e) (.var 0)
    |> .lam .unrestricted live .nat

def measure (name : String) (n : Nat) (c : Code) : IO Unit := do
  let start ← IO.monoNanosNow
  match project (n+32) c with
  | .ok (_,some _) => IO.println s!"{name},{n},{((← IO.monoNanosNow)-start)/1000}"
  | .ok (_,none) => throw <| IO.userError "missing projection"
  | .error e => throw <| IO.userError s!"{repr e}"
end Cost

def main (args : List String) : IO Unit := do
  IO.println "case,n,microseconds"
  for n in (if args.isEmpty then [32,64,128,256] else args.map String.toNat!) do
    Cost.measure "nested" n (Cost.nested n)
    Cost.measure "batch" n (Cost.batch n)
    Cost.measure "linear" n (Cost.linear n false)
    Cost.measure "reverse" n (Cost.linear n true)
