import research.Workload

open Yuta Yuta.Pilot Yuta.Pilot.Checker
namespace Cost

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
