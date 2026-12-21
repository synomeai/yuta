import K10.Completion

open Yuta.K10.Storage Completion

-- Freshly link the source each time, without process startup or execution.
-- Alternate the two assignments. Consume a field of each successful image.
@[noinline] def checkOne (src mode : String) (flip : Bool) : Except String Nat := do
  let (a,b) := if flip then ("reverse","forward") else ("forward","reverse")
  if mode == "baseline" then
    let img ← link src a b
    return img.ticket.verified.client.label.length
  let args := if mode == "manual" then ["manual","copy",s!"{a}:{b}:copy","copy"]
              else ["auto","copy"]
  let (l,_,_) ← linkPlan src a b args
  return l.plan.image.ticket.verified.client.label.length

def main : IO Unit := do
  let src ← IO.FS.readFile "Examples/Retry/Retry.yuta"
  let modes := #["baseline","manual","auto"]
  let n := 2000
  for round in [:10] do
    for offset in [:3] do
      let mode := modes[(round+offset)%3]!
      let mut count := 0
      let start ← IO.monoNanosNow
      for i in [:n] do
        match checkOne src mode (i%2 == 0) with
        | .error err => throw (IO.userError err)
        | .ok len => count := count + len
      let elapsed := (← IO.monoNanosNow) - start
      unless count == n * 5 do throw (IO.userError "unexpected client")
      if round > 0 then IO.println s!"{mode} {elapsed / n}"
