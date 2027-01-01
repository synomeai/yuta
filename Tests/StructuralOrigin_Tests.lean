import Yuta.Kernel_Copyable_Acceptance
import Yuta.Kernel_StructuralOrigin_Arity
import Tests.TypeProjection
import Yuta.Kernel_StructuralOrigin_Kernel
import Yuta.Kernel_StructuralOrigin_Transport
import Yuta.Kernel_StructuralOrigin_Local

open Yuta in
run_cmd do
  Foundation.auditUsage [``Structural.Valid, ``Structural.Module]
    [``Origin.Rules.Route.redex, ``Origin.Rules.Route.elim, ``Structural.combine,
     ``Structural.permit, ``Structural.arms, ``Structural.limit, ``Structural.armCount,
     ``Structural.Hand, ``Structural.edges, ``Structural.balance]
    [``Admission.copies, ``Admission.Copyable, ``Admission.marks, ``Admission.Asks,
     ``Admission.Gives, ``Admission.Filled, ``Origin.permits, ``Origin.policy, ``Origin.allows,
     ``Origin.active, ``Origin.canRepeat, ``Origin.ceiling, ``Origin.forget, ``Origin.Shape]
    [``Admission.Asks, ``Origin.forget]

namespace Yuta.Structural
open Yuta.Admission Yuta.Admission.Unsettled Yuta.Term Yuta.Typing in
/-- The structural route records both counts, including the mixed case. -/
theorem route_iff_old {D : Fams} {S : Scope} (ok : Ready D.sig) (w : Formed D.sig S.ctx)
    {live t v} (j : Has D.sig S.ctx (S.at_ t)) :
    Route D S live t v ↔ ∃ u, Old.Admit D S live t u ∧ readCounts u = v :=
  Old.projection.image projection readCounts (fun _ => rfl)
    (Old.guards ok) untyped (fun _ => w) (fun _ => j)

#print axioms route_iff_old

open Yuta.Term Yuta.Metatheory Yuta.Typing

-- Check the derived tests even on raw counts outside the image of readCounts.
example : rules.zero = fun _ _ => 0 := rfl
example (g : Ctx) (u : CountsAt) :
    rules.reusable g u ↔
    ∀ i b, g[i]? = some b → combine (· + ·) (limit b.mode) (u i) = limit b.mode := by
  refine forall_congr' fun i => forall_congr' fun b => forall_congr' fun _ => ?_
  rw [funext_iff]
  apply forall_congr'
  intro c
  simp only [rules,combine,beq_self_eq_true,↓reduceIte,Nat.mul_one,balance]
  have bound : limit b.mode c ≤ 2 := by rw [← limit_eq]; exact YutaUsage.rank_le _
  simp only [Nat.min_eq_right bound,bne_iff_ne]
  omega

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

#print axioms projection
#print axioms route
#print axioms route_exact
#print axioms counts_injective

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
#print axioms decode_range
#print axioms Yuta.Origin.Reference.weight_mark
#print axioms request_iff
#print axioms weight_range
#print axioms mixed_view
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
