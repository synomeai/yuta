import research.Lookup
import research.Workload

open Yuta Yuta.Pilot Yuta.Pilot.Checker Cost

namespace LookupBench

-- Isolate the outer function lookup of Cost.linear from the remaining work.
def context (n : Nat) : Ctx :=
  let ty := (List.range n).foldl (fun t _ => Expr.pi .linear lin (.const "Nat") t) (.const "Nat")
  List.replicate n (lin, (.const "Nat")) ++ [(lin, ty)]

@[noinline] def sample (once : Bool) (g : Ctx) (i : Nat) : IO Nat := do
  let start ← IO.monoNanosNow
  let r := if once then Lookup.entryOnce g i else entry g i
  match r with
  | .error _ => throw <| IO.userError "unbound function"
  | .ok p =>
    let stop ← IO.monoNanosNow
    unless p.val.1 == lin do throw <| IO.userError "wrong binder"
    return stop - start

def median (xs : Array Nat) := (xs.qsort (· < ·))[xs.size / 2]!
end LookupBench

open LookupBench
def main : IO Unit := do
  IO.println "n,old_ns,once_ns"
  for n in [128,256,512,1024] do
    let g := context n
    let .ok x := entry g n | throw <| IO.userError "old failed"
    let .ok y := Lookup.entryOnce g n | throw <| IO.userError "new failed"
    unless x.val == y.val do throw <| IO.userError "disagreement"
    let mut before := #[]
    let mut after := #[]
    for i in [:15] do
      if i % 2 == 0 then
        before := before.push (← sample false g n)
        after := after.push (← sample true g n)
      else
        after := after.push (← sample true g n)
        before := before.push (← sample false g n)
    IO.println s!"{n},{median before},{median after}"
