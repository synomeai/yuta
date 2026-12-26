import research.kernel.UK2.Acceptance

/- Fixed receiver, simultaneous obligations, closed globals. The syntax,
   inference and conversion functions are the existing UK ones. -/
namespace M1
open UK2

-- No declared type or resource report from the producer is trusted.
def bindInputs : List Expr → List Expr → E (List Part)
  | [], [] => .ok []
  | a::as, t::ts => do return ⟨a,t⟩ :: (← bindInputs as ts)
  | _, _ => .error "requirement count"

def verify (n : Nat) (d : Env) (g : Ctx) (as ts : List Expr) :=
  do batchAt n d g (← bindInputs as ts) true

end M1
