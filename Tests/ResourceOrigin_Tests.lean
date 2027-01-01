import Yuta.Kernel_ResourceOrigin_Structural
import Yuta.Surface_ResourceOrigin_Observation
import Yuta.Kernel_ResourceOrigin_Balance
import Yuta.Kernel_ResourceOrigin_Choices
import Yuta.Kernel_Closure_Cut
import Yuta.Kernel_ResourceOrigin_History

namespace Yuta.Origin

open Closure Yuta.Term Yuta.Metatheory YutaUsage in
/-- UK-H67 fixes the linear action. Covering all permitted paths and
being permitted fixes the scalar after projection. -/
theorem forcedCut (p : Port) (v : Uses) (F : D → Uses → Uses) (h : Cut.Extends v F)
    (a : D) (legal : permits p (forget a))
    (covers : ∀ s, permits p s → Below s (forget a)) (u : Uses) (i : Nat) :
    proj (F a u) i = add (mul (ceiling p) (proj v i)) (proj u i) := by
  rw [Cut.forced h]
  simp only [Cut.chargeArg,proj,plus,times,merge,scale,(maximum p _).mp ⟨legal,covers⟩]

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

/-- The obstruction persists even when a test only has to answer on
bills realized by checked terms in a single fixed frame. -/
theorem noMixedTest :
    ¬ ∃ check : Shape → Prop, ∀ t a u,
      Yuta.Admission.TermOK Closure.Separation.d Closure.Separation.s t a u →
      (YutaUsage.Fits .mixed (u 0) ↔ check (forget (u 0))) := by
  rintro ⟨check,h⟩
  apply (five_iff (· = .mixed)).mp _ rfl
  refine ⟨fun _ => check, ?_⟩
  rintro _ rfl x
  obtain ⟨t,a,u,ok,rfl⟩ := Real.allSix x
  exact h t a u ok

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
#print axioms cut
#print axioms forcedCut
#print axioms nonUnique
#print axioms leastBalance
#print axioms branch
#print axioms Real.noDecision
#print axioms Real.allSix
#print axioms kernelGap
#print axioms noMixedTest
#print axioms five_iff
#print axioms faithful
#print axioms preciseAll
#print axioms History.observational
#print axioms bound
#print axioms History.traceTerm

end Yuta.Origin
