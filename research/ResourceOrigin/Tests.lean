import research.ResourceOrigin.Simultaneous
import research.TypeProjection
import research.ResourceOrigin.Observation
import research.ResourceOrigin.Balance
import research.ResourceOrigin.Cut
import research.ResourceOrigin.Witness
import research.ResourceOrigin.History

open Yuta in
run_cmd do
  Foundation.auditUsage [``Rebuilt.Valid, ``Rebuilt.Module]
    [``Origin.Rules.Route.redex, ``Origin.Rules.Route.elim, ``Origin.plug,
     ``Origin.permits, ``Origin.spend, ``Admission.Copyable]
    [] [``Origin.forget]

namespace Yuta.Origin

/-- Exact demands refine the permission quotient strictly, on real
declarations over one and the same already built frame. -/
theorem kernelGap :
    Yuta.Admission.Built Closure.Separation.d [Closure.Separation.input] ∧
    ∃ t a u w b v,
      Yuta.Admission.TermOK Closure.Separation.d Closure.Separation.s t a u ∧
      Yuta.Admission.TermOK Closure.Separation.d Closure.Separation.s w b v ∧
      forget (u 0) = forget (v 0) ∧ (u 0).get 1 ≠ (v 0).get 1 := by
  obtain ⟨t,a,u,x,p⟩ := Real.allSix mixed
  obtain ⟨w,b,v,y,q⟩ := Real.allSix top
  refine ⟨Closure.Separation.formed,t,a,u,w,b,v,x,y,?_⟩
  rw [p,q]
  exact ⟨rfl,by decide⟩

#guard shape [true,false] == shape [true,true]
#guard shape [true] != shape [true,false]
#guard shape [false] != shape []
#guard shape (plug [true,true] [false]) == .hiddenMany
#guard shape (plug [false] [true,true]) == .hiddenMany
#guard shape (plug [false,true] []) == .empty

#print axioms Multi.transport
#print axioms Multi.chain
#print axioms Multi.alias
#print axioms permission
#print axioms reflect
#print axioms contextual
#print axioms same
#print axioms Joint.both
#print axioms minimal
#print axioms substitution
#print axioms summary
#print axioms closed
#print axioms independent
#print axioms omitted
#print axioms maximum
#print axioms repeatFromTests
#print axioms noCollapse
#print axioms mark
#print axioms appendD
#print axioms plugD
#print axioms fitsPaths
#print axioms ontoD
#print axioms refined
#print axioms precise
#print axioms cap
#print axioms reuse
#print axioms forcedCut
#print axioms nonUnique
#print axioms leastBalance
#print axioms branch
#print axioms Real.noDecision
#print axioms Real.allSix
#print axioms kernelGap
#print axioms Rebuilt.usage
#print axioms Rebuilt.term
#print axioms Rebuilt.least
#print axioms Rebuilt.entry
#print axioms Rebuilt.moduleOK

end Yuta.Origin
