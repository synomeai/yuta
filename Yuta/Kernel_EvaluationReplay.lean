import Yuta.Kernel_NormalizationReplay
import Yuta.Kernel_IdentityPreservation

/- Proof generators return ordinary UK2 terms. No generated Lean propositions. -/
namespace Yuta.EvaluationModel
open Yuta.Term Yuta.Term.Expr

def shared := YutaUsage.Grant.reuse

def reject {α : Type} (label reason : String) (r : E α) : E Unit := do
  match r with
  | .ok _ => throw s!"{label}: accepted"
  | .error e => unless e.startsWith reason do throw s!"{label}: {e}"

-- A proof of equality between a fold and a closed reference function.
-- The candidate generator recognizes a single recursive successor. The
-- checker independently computes both branch goals from the supplied law.
def foldAgreement (d : Env) (key eqId : String) (out fn spec : Expr) : E Part := do
  let dom := fam key []
  let .lam _ _ _ (.elim _ [[],[true]] _ [_,stepFn] (.var 0)) := fn
    | throw "expected a unary fold"
  let base := intro key 0 []
  let mot := lam .many .index dom (fam eqId [app fn (.var 0),app spec (.var 0)])
  let stepCase := congruent eqId eqId out (fun y => apps stepFn [base,y]) (.var 0)
  let body ← derive d [⟨lin,dom⟩] key .recurse mot (.var 0)
    [reflAt eqId (.app spec base),stepCase]
  let goal := pi .once lin dom (.app mot (.var 0))
  let cert := lam .once lin dom body
  discard <| Request.fill ⟨[],goal⟩ d cert
  return ⟨goal,cert⟩

end Yuta.EvaluationModel
