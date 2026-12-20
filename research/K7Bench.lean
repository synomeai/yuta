import research.K6
import Tests.K7

open Yuta Research.K6

namespace K7Bench

-- Both clients receive one abstract package, and return the same type.
-- K2 builds the delayed relay. K7 opens and repacks the input immediately.
@[noinline] def old (fuel : Nat) (b : Mixed.Mode) :=
  (K2.Conv.compile fuel (Encoded.hidden b) (Encoded.relay b)).isSome

@[noinline] def candidate (fuel : Nat) (b : Mixed.Mode) :=
  (K7.compile fuel (K7.Tests.hidden b) (K7.Tests.relay b)).isSome

def batch (test : Nat → Mixed.Mode → Bool) (b : Mixed.Mode) (count : Nat) : IO Nat := do
  let start ← IO.monoNanosNow
  for i in [:count] do
    unless test (12 + i % 2) b do throw (IO.userError "rejected relay")
  return ((← IO.monoNanosNow) - start) / count

def compareMode (b : Mixed.Mode) : IO Unit := do
  let _ ← batch old b 50
  let _ ← batch candidate b 50
  let mut lhs := #[]
  let mut rhs := #[]
  for i in [:11] do
    if i % 2 == 0 then
      lhs := lhs.push (← batch old b 500)
      rhs := rhs.push (← batch candidate b 500)
    else
      rhs := rhs.push (← batch candidate b 500)
      lhs := lhs.push (← batch old b 500)
  IO.println s!"{repr b},{(lhs.qsort (· < ·))[5]!},{(rhs.qsort (· < ·))[5]!}"

end K7Bench

def main : IO Unit := do
  IO.println "field,K2_median_ns,K7_median_ns"
  K7Bench.compareMode .linear
  K7Bench.compareMode .erased
