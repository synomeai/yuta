import Yuta.Surface.Dependencies

namespace SpecDependencies
open Surface UK2

private def project (a : Expr) : Option (Nat × List Nat) := do
  let d ← (default : Surface.Kernel).push (.const "A" ⟨.index,.univ 0⟩ none)
  let d ← d.push (.const "X" ⟨.index,.univ 0⟩ none)
  let d ← d.push (.const "x" ⟨.pass .reuse,.global "A"⟩ none)
  let d ← d.push (.const "Y" ⟨.index,.univ 0⟩ none)
  let z ← d.project? (.global "x") a
  return (z.direct,z.positions)

-- Placement contracts the redex, but checking its argument still needs X.
#guard project (.global "A") == some (10,[1,3])
#guard project (.app (.lam .many .index (.univ 0) (.global "A")) (.global "X")) == some (14,[1,3])
#guard (project (.app (.lam .many .index (.univ 0) (.global "A")) (.global "missing"))).isNone
#guard (project (.global "X")).isNone

-- The term alone requests position 0. Its type requests 2, whose type requests 3.
#guard Param.dependencies [⟨.index,.var 1⟩,⟨.index,.univ 0⟩,⟨.index,.var 0⟩,⟨.index,.univ 1⟩] 1 == [0,2,3]

#print axioms Surface.Kernel.project_ok
#print axioms Surface.Kernel.project_iff
#print axioms Surface.Kernel.project_selected
#print axioms OneContext.Linked.exchange
#print axioms OneContext.Filling.trans
end SpecDependencies
