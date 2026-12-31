import Yuta.Surface.Reopen

namespace Tests.Reopen
open Surface Yuta.Term Expr

private def runCase : Option Bool := do
  let N := fam "N" []
  let z := intro "N" 0 []
  let s := intro "N" 1 [z]
  let d ← (default : Surface.Kernel).push (.data "N" true false
    ⟨[],[⟨[],[]⟩,⟨[.child (.pass .reuse) []],[]⟩]⟩ none)
  let d ← d.push (.const "f" ⟨.pass .reuse,N⟩ (some z))
  let d ← d.push (.const "alias" ⟨.pass .reuse,N⟩ (some (.global "f")))
  let d ← d.push (.const "client" ⟨.pass .reuse,N⟩ (some (.global "alias")))
  let d ← d.push (.const "other" ⟨.pass .reuse,N⟩ none)
  let t := global "client"
  let closed ← d.project? t N
  let o ← d.reopen? "f" t N
  return closed.positions == [] && o.project.positions == [1] &&
    (o.project.instantiate (fun i => if i == 1 then d.entry s else d.entry z)).1 == d.entry s &&
    (d.reopen? "other" t N).isNone && (d.reopen? "missing" t N).isNone

#guard runCase == some true

private def conversion : Option Bool := do
  let d ← (default : Surface.Kernel).push (.const "A" ⟨.index,.univ 2⟩ (some (.univ 1)))
  let t := univ 0
  let a := global "A"
  let d' ← d.push (.const "x" ⟨.index,a⟩ (some t))
  -- Opening A itself is legal. Both uses of A as definitionally Type 1 fail.
  let _ ← d.reopen? "A" t (.univ 1)
  return d.accepts t a && (d.reopen? "A" t a).isNone &&
    d'.accepts t (.univ 1) && (d'.reopen? "A" t (.univ 1)).isNone

#guard conversion == some true
end Tests.Reopen

#print axioms Yuta.Admission.reopenAt
#print axioms Surface.Kernel.Opened.typed
#print axioms Surface.Kernel.Opened.replace
#print axioms Surface.Kernel.Opened.roundtrip
