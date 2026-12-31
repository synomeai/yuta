import research.ProbeTerms
import research.AdmissionPreservation

namespace Yuta.Decision.Total.Probe
open Yuta.Term Yuta.Metatheory YutaUsage

private def matrix : E Nat := do
  let ms : List Mode := [.index,lin,.pass .erased,.pass .reuse,.pass .ghostReuse]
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
  unless n == 30 do throw (IO.userError "matrix size")
  IO.println s!"Phase B prime: {n} prefixes, three probes each"
end Yuta.Decision.Total.Probe
