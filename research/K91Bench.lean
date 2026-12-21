import research.K91E
open Research.K91E Yuta.K7

def batch (test : Nat → Term 0 → Term 0 → Bool) (f : Nat) (a b : Term 0) : IO Nat := do
  let start ← IO.monoNanosNow
  for i in [:250] do
    unless test (f + i % 2) a b do throw (IO.userError "missing equality")
  return ((← IO.monoNanosNow) - start) / 250

def main : IO Unit := do
  IO.println "depth,case,full_ns,staged_ns"
  for n in [16,64,256] do
    for (name,a,b) in workloads n do
      let f := n+4
      unless (check f .nil a).isSome && (check f .nil b).isSome do
        throw (IO.userError "invalid workload")
      let _ ← batch full f a b
      let _ ← batch staged f a b
      let mut x := #[]
      let mut y := #[]
      for i in [:9] do
        if i % 2 == 0 then
          x := x.push (← batch full f a b)
          y := y.push (← batch staged f a b)
        else
          y := y.push (← batch staged f a b)
          x := x.push (← batch full f a b)
      IO.println s!"{n},{name},{(x.qsort (· < ·))[4]!},{(y.qsort (· < ·))[4]!}"
