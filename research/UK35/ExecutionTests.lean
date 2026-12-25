import research.UK35.Execution
import research.UK35.Bridge
import YutaLang.Laws

namespace UK35.Execution.Tests
open UK2

private def spec := "Spec Example {
  inductive Bit { Off; On; }
  fn reuse id(linear x: Bit): Bit;
  law off : id(Off) = Off;
  law on : id(On) = On;
}"
private def impl := "Impl Direct : Spec.Example { fn id(x) { x } }"
private def proof := "Proof P : Spec.Example for Impl.Direct {
  fn off { fields Off; }
  fn on { fields On; }
}"

private def reject {α} (x : Except Failure α) (why : Failure) : E Unit := do
  let .error actual := x | throw "unexpected success"
  unless actual == why do throw s!"wrong failure: {repr actual}"

private def change := "Impl Direct : Spec.Example { fn id(x) {
  case x { Off => On; On => Off; }
} }"

private def check : E Unit := do
  let p ← UK35.Bridge.verify spec impl (some proof)
  let input := Expr.intro "Example.Bit" 0 []
  let c ← p.apply "id" input
  let r ← (Execution.run c.checked c.budget 64 64).mapError reprStr
  unless r.dynamic do throw "not a dynamic backend"
  let law ← (r.prove input).mapError reprStr
  let other := Expr.intro "Example.Bit" 1 []
  reject (r.prove other) .law
  reject (Execution.run c.checked c.budget 0 64) (.budget "compilation budget")
  reject (Execution.run c.checked c.budget 64 0) (.budget conversionExhausted)
  discard ((law.reuse p.env).mapError reprStr)
  if (UK35.Bridge.verify spec change (some proof)).isOk then throw "stale product proof"
  let s ← YutaLang.Laws.readSpec spec
  let b ← UK35.Bridge.compile (← (YutaLang.Laws.implP s).run change)
  let some _ := compareTables p.env b.env | throw "interface should match"
  reject (law.reuse b.env) .stale
  let .dynamic code := r.backend | throw "unreachable"
  if (code.hit b.env).isSome then throw "stale code"
  let y ← b.apply "id" input
  let z ← (Execution.run y.checked y.budget 64 64).mapError reprStr
  if z.dynamic then throw "unsupported elimination counted as dynamic"
  unless (← z.execute) == .node "Example.Bit" 1 [] do throw "wrong fallback"
  reject (z.prove input) .law
  discard ((z.prove other).mapError reprStr)
  unless (← r.execute) == .node "Example.Bit" 0 [] do throw "wrong result"

  let failure := "dead or missing slot"
  let .error msg := UK3.Dynamic.gen p.env 10 [false] (.var 0) | throw "dead slot accepted"
  unless generationFailure msg == .internal failure do throw "masked internal error"

#eval check
#guard check.isOk
end UK35.Execution.Tests
