import Yuta.Surface.FromRuns
import Tests.SourceProof.Inputs
import Tests.SourceProof.Preservation

namespace Surface.Reread.Judgement
open Yuta.Term Yuta.Metatheory
open _root_.Yuta.Typing (Sig)

variable {s : Sig} {M : Marks} {all : List Spec} {L : String → Prop}
  {v : View} {c : Case} {θ : SigMap} {home : String} {K : Nat}

theorem globals (h : Knows s M all home K θ v) :
    Globals (language s M v θ) all home K := by
  rintro x t a ⟨f,nm,rfl,rfl⟩ p ts N J w le ev
  exact (h x f nm).2 p ts N J w le ev

theorem values {ρ Γ} (h : Reread.Env s M all K θ ρ Γ) :
    Values (language s M v θ) all K ρ (inputs θ Γ) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons a ih

theorem Extracts.bodies {fragment} (h : Extracts s M fragment) : BodyRule s M all fragment := by
  intro hs v c L θ p name e a t y home K N ρ w H ka kt ok frag seen ev
  exact (h H ka kt ok frag).sound (factsTrue H.good.facts)
    (globals seen.knows) (values seen.env) ev

#print axioms Extracts.bodies
end Surface.Reread.Judgement

namespace Surface.Reread.Judgement
open Yuta.Term Yuta.Metatheory
open _root_.Yuta.Typing (Sig Declared)
open Yuta.Admission.Moves (El)

variable {s : Sig} {M : Marks} {all : List Spec} {L : String → Prop}
  {v : View} {c first d : Case} {θ : SigMap} {x : R Unit} {Φ : Equations}

/- The extra condition on the view already follows from Sees, before
the use of the source evaluation in the body theorem. -/
theorem ExtractsNamed.bodies {fragment} (h : ExtractsNamed s M fragment) :
    BodyRule s M all fragment := by
  intro hs v c L θ p name e a t y home K N ρ w H ka kt ok frag seen ev
  exact Extracts.bodies h H ka kt ok ⟨fun x f nm => (seen.knows x f nm).1,frag⟩ seen ev
#print axioms ExtractsNamed.bodies
end Surface.Reread.Judgement
