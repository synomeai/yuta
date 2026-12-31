import research.StructuralOrigin.Arity
import research.TypeProjection
import research.StructuralOrigin.Kernel
import research.StructuralOrigin.Transport
import research.StructuralOrigin.Local

open Yuta in
run_cmd do
  Foundation.auditUsage [``Structural.Valid, ``Structural.Module]
    [``Origin.Rules.Route.redex, ``Origin.Rules.Route.elim, ``Origin.plug,
     ``Structural.permit, ``Structural.arms, ``Structural.limit, ``Origin.spendWith,
     ``Structural.Hand, ``Structural.edges, ``Structural.balance]
    [``Admission.copies, ``Admission.Copyable, ``Admission.marks, ``Admission.Asks,
     ``Admission.Gives, ``Admission.Filled, ``Origin.permits, ``Origin.policy, ``Origin.allows,
     ``Origin.active, ``Origin.canRepeat, ``Origin.ceiling, ``Origin.through, ``Origin.spend]
    [``Admission.Asks, ``Origin.forget]

namespace Yuta.Structural
open Yuta.Term Yuta.Metatheory Yuta.Typing

def family (share : Option (List Nat)) : Sig :=
  { fams := [⟨"Box",0,share,⟨[],[]⟩⟩] }

theorem declaration (m : Mask) :
    Diagonal (family (some [])) m (.fam "Box" []) ∧
    ¬ Diagonal (family none) m (.fam "Box" []) := by
  have e : Compute.settled (.fam "Box" []) = true := by simp [Compute.settled]
  rw [normal .refl e,normal .refl e]
  have x : edges (family (some [])) (.fam "Box" []) = [] := by rw [edges]; rfl
  have y : edges (family none) (.fam "Box" []) = [none] := by rw [edges]; rfl
  simp [x,y,Clear,released]

theorem annotation :
    (∀ w, Accept .index w ↔ Accept .copied w) ∧
    Diagonal {} (mask [⟨.copied,.univ 0⟩]) (.var 0) ∧
    ¬ Diagonal {} (mask [⟨.index,.univ 0⟩]) (.var 0) := by
  simp only [path,variableTest]
  exact ⟨fun _ => Iff.rfl,rfl,by decide⟩

end Yuta.Structural

open Yuta.Rigidity Yuta.Structural

#print axioms rules_eq

#print axioms Forward.scale
#print axioms Forward.period
#print axioms Forward.trichotomy
#print axioms Forward.criterion
#print axioms Forward.strict
#print axioms Forward.realize
#print axioms dichotomy
#print axioms noRetract
#print axioms noExtension
#print axioms periodic
#print axioms odd
#print axioms minimal
#print axioms represent
#print axioms classify
#print axioms pathClasses
#print axioms unique
#print axioms asymmetric
#print axioms original
#print axioms noCreation
#print axioms exactCopy
#print axioms hand
#print axioms principal
#print axioms transfer
#print axioms weakest
#print axioms betaGap
#print axioms annotation
#print axioms declaration
#print axioms term
#print axioms least
#print axioms entry
#print axioms moduleOK
#print axioms Yuta.Arity.classify
#print axioms Yuta.Arity.criterion
#print axioms Yuta.Arity.nonPeriodic
