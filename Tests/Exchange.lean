import K11.Exchange

namespace Yuta.K11.Exchange.Tests
open Delivery Lean

def client : Client :=
  ⟨(include_str "../Examples/VerifiedBuffer/Spec.yuta") ++
   (include_str "../Examples/VerifiedBuffer/Model.yuta") ++
   (include_str "../Examples/VerifiedBuffer/Replace.yuta") ++
   (include_str "../Examples/VerifiedBuffer/StateSpec.yuta") ++
   (include_str "../Examples/Link/Entry.yuta") ++
   (include_str "../Examples/VerifiedBuffer/Specialize.yuta"),
   ⟨"edit","Edit","WriteLeft","correct","runEdit","LeftState"⟩,
   (include_str "../Examples/VerifiedBuffer/Run.yuta") ++
   (include_str "../Examples/Link/Finish.yuta")⟩

def direct := include_str "../Examples/Environment/WriteLeft.yuta"
def splitSrc := include_str "../Examples/Environment/WriteSplit.yuta"
def proof := include_str "../Examples/VerifiedBuffer/Proof.yuta"

def test : Except String Unit := do
  checkClient client
  let c : Client ← fromJson? (← Json.parse (toJson client).compress)
  let base ← pack "base" c.foundation []
  let a ← pack "provider" (direct ++ proof) [base]
  let b ← pack "provider" (splitSrc ++ proof) [base]
  let ia ← issue (policy c) (← bind c a)
  let ib ← issue (policy c) (← bind c b)
  let x ← install c a ia
  let y ← install c b ib
  unless x.code != y.code do throw "expected distinct code"
  if (install c b ia).toOption.isSome then throw "stale installation"
  if (pack "provider" ((direct.replace "write(x,data),y" "write(y,data),x") ++ proof)
      [base]).toOption.isSome then throw "wrong side"
  -- Same result follows by unfolding the direct implementation, but the
  -- derivation below does not follow from an opaque edit variable alone.
  let body := "lam many index V:U0. lam many index T:U0. lam many index old:V. lam many index tail:T. lam many index right:Buf(V,T). lam many index value:V. lam once index P:pi many index r:Result(V,T). U0. lam once linear h:P(pack(Result(V,T),pack(Changed(V,T),old,pack(Buf(V,T),value,tail)),right)). h"
  let leak := {c with source := c.source.replace "specialize(edit,correct)" body}
  Linker.fragment c.foundation [a.body.source,leak.source]
  if (checkClient leak).toOption.isSome then throw "provider unfolded"

end Yuta.K11.Exchange.Tests

def main : IO Unit := do
  IO.ofExcept Yuta.K11.Exchange.Tests.test
  IO.println "exchange tests passed"
