import research.ExchangePublicKernel
import research.PrinciplesRulesSource

open Surface Yuta.Foundation
open PublicSame.KernelTest

theorem separated {x y : Kernel} {k : String} (ne : (x.look k 0 == y.look k 0) = false) :
    ¬ Same Link.sys x y := by
  intro h
  have eq := congrArg (fun v : Link.View => v.lookup k) ((stable Link.sys).see h)
  have e : x.look k 0 = y.look k 0 := eq
  simp [e] at ne

private def loadKernel (paths : List String) : ExceptT String IO Kernel := do
  let modules ← paths.mapM fun (p : String) => do MonadExcept.ofExcept (parse p (← IO.FS.readFile p))
  return (release (← MonadExcept.ofExcept (certify build modules.flatten))).world.env.kernel

private def probe (args : List String) : ExceptT String IO String := do
  let left := args.takeWhile (· != "--")
  let right := args.drop (left.length + 1)
  if left.isEmpty || right.isEmpty || right.contains "--" then
    throw "usage: Probe.lean OLD... -- NEW..."
  let x ← loadKernel left
  let y ← loadKernel right
  if check x y then return "same"
  for k in x.level.keys ++ y.level.keys do
    if (x.look k 0 == y.look k 0) = false then return "different lookup " ++ k
  return "unknown"

def main (args : List String) : IO UInt32 := do
  match ← (probe args).run with
  | .ok answer => IO.println answer; return 0
  | .error e => IO.eprintln e; return 2
