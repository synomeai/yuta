import Yuta.Surface.EquationStep
import Tests.SourceProof.Values

namespace Surface.Reread.EquationStep
open Yuta.Term Yuta.Metatheory
open Yuta.Admission.Many (erase)
/-- The source-side pattern step. marksOf and marked? must rule out a
data constructor with the same mapped family as equality. -/
theorem chooseRefl {s M all K w t k ix p body rest}
    (noData : ∀ j x, ¬ Marks.ctor M k j x)
    (value : At s M all K w t (.fam k ix)) :
    Meaning.choose ((.ctor p "refl" [],body)::rest) w = some ([],body) := by
  rw [At.eq] at value
  cases value with
  | proof => rfl
  | pair q => exact q.symm.sigmaFam.elim
  | fn q => exact q.symm.piFam.elim
  | con q _ m =>
    obtain ⟨rfl,_⟩ := q.ofFam
    exact (noData _ _ m).elim

end Surface.Reread.EquationStep
