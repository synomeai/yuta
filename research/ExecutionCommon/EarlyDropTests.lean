import EarlyDrop
import DependencyRun
import ContextTests

namespace Arena.EarlyDrop.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests Arena.Live.Tests Arena.Transfer.Tests
def nestedPair := Expr.sigma linear linear pair bit

-- Test fixture: change only the final introductions. No optimizer is installed.
def probe := do
  let k ← bitD
  let o ← Fused.compile k (.pack nestedPair twiceCapture onBit) nestedPair
  let p := o.program
  let outer :: .drop 1 :: .drop 1 :: .pack l r :: rest := p.entry.reverse | none
  if l != linear || r != linear then none else
  let early : Program := {p with entry := rest.reverse ++ [Op.drop 2,.drop 2,.pack l r,outer]}
  let (s,v) ← o.runRegions 128
  let (t,w) ← ContextRun.evaluate k.fams.sig early 128
  let (u,z) ← DependencyRun.evaluate early 128
  let (.pair,outerFields) ← Pop.get t.rows 6 | none
  let (.pair,innerFields) ← Pop.get t.rows 5 | none
  let (.node _ 0,[]) ← Pop.get t.rows 1 | none
  let (.node _ 1,[]) ← Pop.get t.rows 0 | none
  return s.rows.map Prod.fst == [6,5,3,1,0] && t.rows.map Prod.fst == [6,5,1,0] &&
    u.rows.map Prod.fst == [6,5,1,0] && v == Value.ptr 6 && v == w && w == z &&
    Model.vals outerFields == [Value.ptr 5,Value.ptr 0] && Model.vals innerFields == [Value.ptr 1,Value.ptr 1]
#guard probe == some true
end Arena.EarlyDrop.Tests
