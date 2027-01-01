import Yuta.Surface_Obligation

namespace Tests.Obligation
open Surface Yuta.Term Expr

private def query : Option Bool := do
  let d ← (default : Surface.Kernel).push (.const "A" ⟨.index,.univ 2⟩ (some (.univ 1)))
  let t := univ 0
  let a := global "A"
  let r ← d.diagnose? "A" t a
  let d' ← d.push (.const "alias" ⟨.index,.univ 2⟩ (some a))
  let d' ← d'.push (.const "x" ⟨.index,.global "alias"⟩ (some t))
  let d' ← d'.push (.const "extra" ⟨.index,.univ 1⟩ (some t))
  let q ← d'.diagnose? "A" t (.univ 1)
  return r.obligation.kind.isNone && r.obligation.gap.inferred == univ 1 &&
    q.obligation.before.length == 1 && q.obligation.kind.isSome &&
    q.obligation.gap.inferred == univ 1 && q.obligation.gap.expected == var 0 &&
    (d.diagnose? "A" t (.univ 1)).isNone && (d.diagnose? "A" t (.univ 0)).isNone

#guard query == some true

-- An open function is constrained only at one argument.
private def point : Option Bool := do
  let A := univ 1
  let d ← (default : Surface.Kernel).push (.const "F"
    ⟨.index,pi .many .index A (univ 2)⟩ (some (lam .many .index A A)))
  let r ← d.diagnose? "F" (univ 0) (app (global "F") (univ 0))
  return r.obligation.gap.inferred == A &&
    r.obligation.gap.expected == app (var 0) (univ 0)

#guard point == some true

end Tests.Obligation

#print axioms Yuta.Admission.Gap.exact
#print axioms Yuta.Admission.Requirement.necessary
#print axioms Surface.Kernel.Diagnostic.original_satisfies
