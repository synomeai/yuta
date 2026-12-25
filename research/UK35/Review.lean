import research.UK35.Pipeline
import Tests.B60
import Tests.Link


namespace UK35.Review
open UK2 YutaLang.Rows YutaLang.Laws UK35.Pipeline
open Std.Internal.Parsec Std.Internal.Parsec.String

def specText := include_str "../../Examples/B60/Spec.yuta"
def proofText := include_str "../../Examples/B60/Proof.yuta"
def inlineText := include_str "../../Examples/B60/Impl.yuta"
def splitText := include_str "../../Examples/B61/Impl.yuta"

def readTree (s : String) := (nodeP <* eof).run s

-- The original product VM and the new backend must both agree with the
-- independent FIFO model. Treat a backend change as a coverage change.
def transition (p : UK35.Bridge.Project) (req want : String) : UK2.E Unit := do
  B60.compare p.product req want
  let s ← lookup p.product.library "step"
  let arg ← encode [] 64 s.dom (← readTree req)
  let expected ← encode [] 64 s.cod (← readTree want)
  let x ← p.apply "step" arg
  let r ← (Execution.run x.checked x.budget 256 256).mapError reprStr
  discard ((r.prove expected).mapError reprStr)
  if r.dynamic then throw "review backend coverage: expected residual eliminator"
  unless (← r.execute) == (← UK25.payload p.env 256 expected) do throw s!"VM mismatch {req}"

def ring (impl : String) : UK2.E Nat := do
  let spec ← readSpec specText
  let checked ← Pipeline.verifyProject specText impl (some proofText)
  let p := checked.project
  unless spec.laws.length == 12 && (← goals spec).length == 12 do throw "coverage"
  discard (Pipeline.verifyProject specText impl none)
  let bad := impl.replace "Taken(One0(a), b)" "Taken(One0(b), a)"
  if (Pipeline.verifyProject specText bad (some proofText)).isOk then throw "product accepted swapped fields"
  let q ← UK35.Bridge.compile (← (implP spec <* eof).run bad)
  unless (← mismatches q.env q.product spec) == ["take1"] do throw "mutation survived"
  let s ← lookup p.product.library "step"
  let x ← p.apply "step" (← encode [] 64 s.dom (← readTree "Pop(Full1(C, B))"))
  let r ← (Execution.run x.checked x.budget 256 256).mapError reprStr
  let l ← (r.prove (← encode [] 64 s.cod (← readTree "Taken(One0(C), B)"))).mapError reprStr
  let .error .stale := l.reuse q.env | throw "stale equation"
  B60.transitionsWith (transition p)

def regression : IO Unit := do
  for (name,src) in [("B60",inlineText),("B61",splitText)] do
    let n ← IO.ofExcept (ring src)
    IO.println s!"{name}: 12 symbolic equations, take1 mismatch, stale evidence refused, {n} FIFO matches (data VM, 0 dynamic)"
end UK35.Review
#eval UK35.Review.regression

namespace UK35.Review
open UK35.Pipeline UK35.Incremental YutaLink.Tests

-- Exercise a cache hit and a fresh receiver failure with identical jobs.
-- The two-slot receiver is an external gate, not inferred from these Bit laws.
def cacheGate : UK2.E Unit := do
  let spec := "Spec S { inductive Bit { O; I; } fn reuse id(linear x: Bit): Bit;
    law zero : id(O) = O; law one : id(I) = I; }"
  let impl := "Impl P : Spec.S { fn id(x) { x } }"
  let p := (← verifyProject spec impl none).project
  let x ← p.apply "id" (.intro "S.Bit" 0 [])
  let jobs : List Job := [⟨"id",x.part.expected,x.part.term,64,p.impl,0,[x.part.term],[]⟩]
  let fresh := fun _ : Unit => aliases (fun i => some ⟨0,i⟩)
  let .ok cold := afterLink fresh ([] : List (Row p.env)) p.env jobs | throw "receiver"
  let .ok warm := afterLink fresh cold p.env jobs | throw "warm receiver"
  unless warm.map (·.reused) == [true] do throw "expected cache hit"
  let .error .collision := afterLink (fun _ => aliases (fun _ => some ⟨0,0⟩)) warm p.env jobs
    | throw "reused against a conflicting allocation"
  if (verifyProject (spec.replace "id(O) = O" "id(O) = I") impl none).isOk then
    throw "accepted changed law"
  if (verifyProject spec (impl.replace "Spec.S" "Spec.Other") none).isOk then
    throw "accepted wrong provider"
#eval cacheGate
#guard cacheGate.isOk
end UK35.Review
