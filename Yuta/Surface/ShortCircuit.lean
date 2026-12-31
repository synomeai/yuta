import Yuta.Surface.Machine

/-! A demand-driven path for closed calls. Keep Machine.evalAt as the
reference semantics. Only bypass a recursive result when the next function
returns a value independent of that result, including its captured environment. -/
namespace Surface.Machine.ShortCircuit
open Yuta.Term

/-- Slot zero would read the result itself. In particular, never skip for a
lambda: it retains the whole frame even if its body ignores this slot. -/
def ignores : Value → Bool
  | .fn _ (.slot (_+1)) | .fn _ .absent | .fn _ (.node _ _ []) => true
  | _ => false

/-- Skip only the hypothesis, after supplying the recursive field itself. -/
abbrev feedWith {B : Type} (skip : WithBody B → Bool)
    (call : WithBody B → WithBody B → E (WithBody B)) (again : WithBody B → E (WithBody B)) :=
  Eval.fields call (fun u y => if skip u then pure .absent else again y)

abbrev fields : Fields := feedWith ignores

abbrev evalAt := evalWith fields
abbrev dispatchAt := dispatchWith fields

end Surface.Machine.ShortCircuit
