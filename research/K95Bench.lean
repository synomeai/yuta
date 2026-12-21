import K95
open Yuta.K95.Graph Yuta.K95.Correlation Yuta.K92

def unwrapIO (r : Result α) : IO α :=
  match r with | .ok x => pure x | .error e => throw (IO.userError (reprStr e))

def median (f : Nat → IO Unit) : IO Nat := do
  let mut a := #[]
  for i in [:7] do
    let start ← IO.monoNanosNow
    f i
    a := a.push ((← IO.monoNanosNow) - start)
  return (a.qsort (· < ·))[3]!

def main : IO Unit := do
  IO.println "depth,method,IR_nodes,build_check_ns,install_and_two_calls_ns"
  for d in [0,3,6,9,12] do
    for (name,build) in [("subst",flat expand),("apply",flat nest),("frame",frames)] do
      let p ← unwrapIO (build d 512)
      unless ← unwrapIO (test 512 p) do throw (IO.userError "round trip")
      let buildNs ← median fun i => do
        let _ ← unwrapIO (build d (512+i))
      let runNs ← median fun i => do
        for j in [:50] do
          unless ← unwrapIO (test (512+i+j) p) do throw (IO.userError "observation")
      IO.println s!"{d},{name},{size p},{buildNs},{runNs/50}"
  IO.println "guards,assignments,enumeration_ns,local_ns"
  for d in [4,8,12,16] do
    let gs := (List.range d).map fun i => (i,i)
    let big ← median fun i => do
      unless enumerate d ((i%d,i%d)::gs) do throw (IO.userError "enum")
    let small ← median fun i => do
      for j in [:1000] do
        unless localCheck (((i+j)%d,(i+j)%d)::gs) do throw (IO.userError "guards")
    IO.println s!"{d},{2^d},{big},{small/1000}"
