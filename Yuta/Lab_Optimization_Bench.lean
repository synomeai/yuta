import Yuta.Surface_Closed
import Yuta.Surface_Optimize

open Surface Surface.Machine Surface.Machine.Optimize Yuta.Term
#print axioms Surface.Machine.Optimize.safe
#print axioms Surface.Machine.Optimize.prepare_agrees

private def ok (e : E α) := IO.ofExcept e

private def timeCalls (f x : Value) (count : Nat) : IO Nat := do
  let start ← IO.monoNanosNow
  for _ in [:count] do
    let v ← ok (enter (evalAt limit) f x)
    unless v matches .node .. do throw (IO.userError "not data")
  return ((← IO.monoNanosNow) - start) / count

private def compareRuns (label : String) (d : Yuta.Term.Env) (f g x : Value) (count : Nat) : IO Unit := do
  let a ← ok (enter (evalAt limit) f x >>= view d)
  let b ← ok (enter (evalAt limit) g x >>= view d)
  unless a == b do throw (IO.userError "different views")
  for i in [:5] do
    let rev := i % 2 == 1
    let u ← timeCalls (if rev then g else f) x count
    let v ← timeCalls (if rev then f else g) x count
    IO.println s!"{label} ns/call {if rev then v else u} {if rev then u else v}"

def main (args : List String) : IO Unit := do
  let [path,target] := args | throw (IO.userError "expected FILE TARGET")
  let ms ← ok (parse path (← IO.FS.readFile path))
  let c ← ok (do (release (← certify build ms)).close)
  let get := fun k => ok ((c.fn ("Fusion." ++ k)).map (·.value))
  let .node k j [ty,bit,nil] ← get "seed" | throw (IO.userError "bad seed")
  let xs := (List.range 128).foldl (fun t _ => Value.node k j [ty,bit,t]) nil
  let d := c.world.env.kernel.families
  compareRuns target d (← get target) (← get (target ++ "Fast")) xs 100
  if target == "before" then
    let idCall := Code.call (.fn (.slot 0)) (.slot 0)
    let body := Code.split (.pair true true idCall (.slot 0)) (.slot 1)
    let f := Value.fn [] body
    let g := prepare rules 16 f
    unless g matches .fn [] (.slot 0) do throw (IO.userError "missed rewrite")
    compareRuns "projection" d f g xs 5000
