import research.B55.Cost
namespace B55
open B54.World

def testPaths : B53.E Nat := do
  let mut count := 0
  for a in casesOf 3 do
    for b in casesOf 3 do
      let plugged := B53.inst (hole a) (source b)
      let m ← B53.infer table true env plugged
      let c ← B54.compile table plugged
      let v ← YutaRun.eval 128 [] c
      let ref ← B53.run 128 [] m.code
      for rs in replies 3 do
        let w := resume (spec a rs 4 5) rs b
        unless (← observe ref rs 4 5) == w && (← drive v rs 4 5) == w &&
          interact (strategy (seqJ a b)) rs 4 5 == w do throw "composition"
        if !w.log.isEmpty && (submit v [] w.cell w.ticket 5).isOk then throw "replay"
        count := count + 1
  unless count == 10140 do throw "coverage"
  for n in [:9] do
    let x ← B54.compile table (source (chain n))
    let y ← B54.compile table (shared n)
    unless nodes x + 9 == 16 * 2^n && nodes y == 7 + 13*n do throw "size"
    for rs in replies n do
      let w := spec (chain n) rs 4 5
      unless (← low x 128 rs 4 5) == w && (← low y 128 rs 4 5) == w do throw "sharing"
  if (B53.infer table true env (ctor B53.lin)).isOk then throw "linear"
  return count

#eval testPaths
#guard testPaths.isOk
end B55
