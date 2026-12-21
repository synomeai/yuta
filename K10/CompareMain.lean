import K10.Compare
import K10.StorageDemo
import K10.Completion
import K10.BufferDemo
import K10.Pilot
import K10.Exchange

open Yuta.K10 Yuta.K10.Compare

@[noinline] def eachK (ds : Batch) (_ : Nat) :=
  ds.all fun (_,t) => (Yuta.K7.check 64 .nil t).isSome
@[noinline] def eachZ (ds : Z.Defs) (_ : Nat) :=
  ds.all fun (_,t) => (Z.check t).isSome

def timeChecks (name : String) (count : Nat) (checks : Array (Nat → Bool)) : IO Unit := do
  let mut times := checks.map (fun _ => #[])
  for r in [:10] do
    for j in [:checks.size] do
      let i := (j+r)%checks.size
      let f := checks[i]!
      let start ← IO.monoNanosNow
      for k in [:count] do
        unless f k do throw (IO.userError s!"{name} check {i}")
      let ns := (← IO.monoNanosNow) - start
      if r > 0 then times := times.set! i (times[i]!.push (ns / count))
  IO.println s!"{name} ns/batch={times.map fun a => (a.qsort (· < ·))[4]!}"

def report (label : String) (ds : Batch) (zs : Z.Defs) (count : Nat)
    (sameType := true) : IO Unit := do
  let (out,n) ← IO.ofExcept (inspect ds zs sameType)
  IO.println s!"{label} terms={ds.length} emitted={out} nodes={n}"
  timeChecks label count #[eachK ds,eachZ zs]

def exampleFile (s : String) := IO.FS.readFile s!"Examples/{s}.yuta"

def main : IO Unit := do
  let mut ds := []
  for name in ["Identity","Swap","Flip","Reflexive","Composition","SameSwap",
               "Exchange/Left","Exchange/Right","Exchange/Fixed"] do
    let batch ← IO.ofExcept (extract (← exampleFile name))
    ds := ds ++ batch
  for (file,fill) in [("Reference",Pilot.implement),("Unproved",Pilot.prove),
                      ("Reader",Pilot.inferSpec),("Move",Pilot.move)] do
    let input ← exampleFile ("Completion/" ++ file)
    let s ← IO.ofExcept (fill input)
    timeChecks file 100 #[
      fun k => (fill (if k%2 == 0 then input else input ++ " ")).toOption.isSome,
      fun k => (verify (if k%2 == 0 then s else s ++ " ")).toOption.isSome]
    IO.println s!"{file} completed bytes={s.utf8ByteSize}"
    ds := ds ++ (← IO.ofExcept (extract s))
  let swap ← exampleFile "Swap"
  let provider ← exampleFile "Exchange/Left"
  timeChecks "build-swap-link-exchange" 100 #[
    fun k => (build (if k%2 == 0 then swap else swap ++ " ")).toOption.isSome,
    fun k => (Exchange.link (if k%2 == 0 then provider else provider ++ " ")).toOption.isSome]
  report "surface" ds (translated ds) 50
  let mut src := ""
  for name in ["A","B","C","D"] do
    let s ← exampleFile ("Self/" ++ name)
    let d ← IO.ofExcept (Self.load s)
    report name d (← IO.ofExcept (Z.load s)) 15
    src := src ++ s
  let all ← IO.ofExcept (Self.load src)
  report "explicit-index" all (← IO.ofExcept (Z.load (src.replace " ghost " " index "))) 10 false
  for depth in [8,32,128,256] do
    let batch := [("linear", chain depth)]
    report s!"depth-{depth}" batch (translated batch) 20
  let unit ← IO.ofExcept (Self.load parameterized)
  report "open-unit" unit (← IO.ofExcept (Z.load parameterized)) 100
  for depth in [0,4,8,10] do
    let s := repeated depth
    let batch ← IO.ofExcept (Self.load s)
    report s!"expanded-{depth}" batch (← IO.ofExcept (Z.load s)) (max 1 (100 / 2^depth))
    let fact := factored depth
    let shared ← IO.ofExcept (Self.load fact)
    report s!"factored-{depth}" shared (← IO.ofExcept (Z.load fact)) 20
    unless smoke batch depth 73 && smoke shared depth 73 do throw (IO.userError "result mismatch")
  let retry ← exampleFile "Retry/Retry"
  let buf ← exampleFile "Buffer/Sample"
  timeChecks "link-102-103-104-105" 500 #[
    fun i => (Retry.certify retry (if i%2 == 0 then Retry.fixed else Retry.switched)).toOption.isSome,
    fun i => (Storage.link retry "forward" (if i%2 == 0 then "forward" else "reverse")).toOption.isSome,
    fun i => (Storage.Completion.linkPlan retry "forward" (if i%2 == 0 then "forward" else "reverse") []).toOption.isSome,
    fun i => (Buffer.demo buf ["check",if i%2 == 0 then "indexed" else "sequential"]).toOption.isSome]
