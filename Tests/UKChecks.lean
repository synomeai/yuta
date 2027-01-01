import Yuta.Kernel_EvaluationUnification
import Yuta.Kernel_EnvironmentNormalization
import Yuta.Kernel_ResourceReduction

namespace Yuta.EvaluationModel
open Yuta.Term

def reject {α : Type} (label reason : String) (r : E α) : E Unit := do
  match r with
  | .ok _ => throw s!"{label}: accepted"
  | .error e => unless e.startsWith reason do throw s!"{label}: {e}"

end Yuta.EvaluationModel
