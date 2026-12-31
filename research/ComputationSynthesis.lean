import research.ResourceBoundary
import research.NormalizationReplay

namespace Yuta.Term.EndToEnd
open Yuta.Term.Tests Expr

def computation : E Unit := do
  let d ← table
  let ty := pi .many lin N N
  let d ← d.extend ⟨"inc",⟨.pass .reuse,ty⟩,.definition (lam .many lin N (s (.var 0)))⟩
  let d ← d.extend ⟨"again",⟨.pass .reuse,ty⟩,.definition (.global "inc")⟩
  let run := app (global "again") z
  unless (← computeAt 96 run) == run do throw "opaque conversion changed"
  let answer ← dataValue d "N" [] run 32
  same answer.result.term (s z)
  reject (dataValue d "N" [] run 1) "conversion budget"
  let d ← declare d "Empty" ⟨[],[]⟩
  reject (dataValue d "Empty" [] (.intro "Empty" 0 []) 32) "invalid constructor"
  reject (dataValue d "Empty" [] z 32) "type mismatch"
  let omegaTerm := lam .once lin N (app (.var 0) (.var 0))
  let loop := app omegaTerm omegaTerm
  reject (computeAt 5 loop) "conversion budget"
  reject (evaluate d ⟨[],N⟩ loop 5) "expected pi"
  let fn := lam .once lin N (s (.var 0))
  let t := app fn (s z)
  let r ← dataValue d "N" [] t 16
  same r.result.term (s (s z))

def synthesis : E Unit := do
  let d ← table
  let pair := sigma lin lin N N
  let goal := Request.mk [] pair
  let some p ← goal.solve d 100 | throw "original pair regression"
  same p.val (pack pair z z)
  let .none ← goal.solve d 100 [] 1 | throw "work bound ignored"
  let dep := sigma .index lin N (atN (.var 0))
  let some dp ← Request.solve ⟨[],dep⟩ d 4 | throw "dependent pair"
  same dp.val (pack dep z nilV)
  -- The first candidate duplicates the variable. The final check forces
  -- search to resume with another second component.
  let one := Request.mk [⟨lin,N⟩] pair
  let some found ← one.solve d 4 | throw "no linear split"
  same found.val (pack pair (.var 0) z)
  let two := Request.mk [⟨lin,N⟩,⟨lin,N⟩] pair
  let some both ← two.solve d 4 | throw "both inputs"
  same both.val (pack pair (.var 0) (.var 1))
  let d ← declare d "Packet" ⟨[],[⟨[.stored (.index N),.stored ⟨lin,atN (.var 0)⟩,
    .stored ⟨lin,N⟩],[]⟩]⟩
  let some packet ← Request.solve ⟨[],fam "Packet" []⟩ d 4 | throw "three fields"
  same packet.val (.intro "Packet" 0 [z,nilV,z])
  let some succ ← Request.solve ⟨[],atN (s z)⟩ d 5 | throw "recursive indexed constructor"
  same succ.val (consV z nilV)
  let d ← d.extend ⟨"only",⟨lin,N⟩,.definition z⟩
  let some g ← goal.solve d 4 | throw "global resource"
  same g.val (pack pair (.global "only") z)
  discard <| evaluate d goal g.val 16
  let d ← declare d "Void" ⟨[],[]⟩
  let .none ← Request.solve ⟨[],.fam "Void" []⟩ d 10 | throw "empty goal"

#eval computation
#eval synthesis
#guard computation.isOk && synthesis.isOk
end Yuta.Term.EndToEnd
