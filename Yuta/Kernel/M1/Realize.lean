import Yuta.Kernel.M1.Scopes
import Yuta.Kernel.M1.Validity
import Yuta.Kernel.UK3.Iota
import Yuta.Kernel.M1.Schema
import Yuta.Kernel.M1.Real
import Yuta.Kernel.UK3.Conservation
namespace M1.Total
open UK2 UK3
open Real
variable {d : Env} {g : Ctx}

-- Only evaluate the continuation after proving its prerequisites.
def both {P Q : Prop} (p : Decidable P) (q : P → Decidable Q) : Decidable (P ∧ Q) := by
  cases p with
  | isFalse bad => exact .isFalse fun h => bad h.1
  | isTrue h =>
    cases q h with
    | isFalse bad => exact .isFalse fun a => bad a.2
    | isTrue b => exact .isTrue ⟨h,b⟩

def budgetR (frame : Ctx) (u : Uses) : Decidable (InBudget frame u) := by
  unfold InBudget
  infer_instance

end M1.Total
