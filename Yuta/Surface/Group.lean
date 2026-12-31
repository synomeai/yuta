import Yuta.Kernel.Syntax

namespace Surface

/-- Share the common eliminator and projection prefixes across all members
before checking them one at a time. -/
def groupEntries {α : Type} (tasks : List α) (terms : List Yuta.Term.Expr) :=
  let bodies := if terms.length > 8 then ShareCommon.shareCommon' terms else terms
  (tasks.zip bodies).zipIdx

theorem groupEntries_eq {α : Type} (tasks : List α) (terms : List Yuta.Term.Expr) :
    groupEntries tasks terms = (tasks.zip terms).zipIdx := by
  unfold groupEntries
  split <;> rfl

end Surface
