import research.ProbeTerms

namespace Yuta.Decision.Total.Probe
open Yuta.Term Yuta.Metatheory YutaUsage

private def matrix : E Nat := do
  let ms : List Grant := [.index,.copied,lin,.erased,.reuse,.ghostReuse,.mixed]
  let mut n := 0
  for m in ms do
    for ts in [[unused,unused],[once,unused],[hidden,unused],
               [once,once],[hidden,hidden],[once,hidden]] do
      let some p := prepare empty (ctx m) [goal,goal] ts | throw "local failure"
      unless results p == probes (remainingAt p) do throw "residual mismatch"
      n := n + 1
  return n

#eval show IO Unit from do
  let n ← IO.ofExcept matrix
  unless n == 42 do throw (IO.userError "matrix size")
  IO.println s!"Phase B prime: {n} prefixes, four probes each"
end Yuta.Decision.Total.Probe
