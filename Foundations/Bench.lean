import Foundations.F6
open Yuta Yuta.F6.Search Yuta.K98.Batch

-- Includes input construction, not discovery of the rule or its proofs.
-- Both paths return all solutions, including an empty or reversed catalog.
@[noinline] def trial (n iteration method : Nat) : Nat :=
  let ids := List.finRange n
  let is := if iteration % 2 == 0 then ids else ids.reverse
  let g := spec n
  let Γ := ctx n
  if method == 2 then
    (indexed Γ g (is.map fun i => (op i,proof i))).length
  else
    let solved := select 12 Γ g (is.map op) (is.reverse.map proof)
    if method == 0 then solved.length
    else (solved.filter (fun t => (K7.compile 12 Γ t).isSome)).length

def timeTrials (n method reps : Nat) : IO Nat := do
  let start ← IO.monoNanosNow
  let mut count := 0
  for i in [:reps] do
    count := count + trial n i method
  let stop ← IO.monoNanosNow
  unless count == n*reps do throw (IO.userError "unexpected solution count")
  return (stop - start) / reps / 1000

def main : IO Unit := do
  IO.println "n, comparisons (batch, indexed, count, equal), us (batch, batch+recheck, indexed+recheck)"
  for n in [1,4,8,16,32] do
    let reps := 256 / n
    let stats := F6.Search.compare n
    let t ← [0,1,2].mapM fun method => timeTrials n method reps
    IO.println s!"{n}, {repr stats}, {t}"
