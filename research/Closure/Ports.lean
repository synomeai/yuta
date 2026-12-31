import Yuta.Kernel.Terms
namespace Yuta.Closure
open Yuta.Term Yuta.Metatheory Yuta.Term.Expr

/-- An arm receives its fields in source order. Its free variables remain free. -/
def openArm (b : Expr) (n : Nat) :=
  apps (lift n b) ((List.range n).reverse.map Expr.var)

/-- Declarations of the three introduction/elimination interfaces.
No rule here specifies the value after substitution. -/
inductive Connect : Expr → Expr → List Expr → Prop where
  | fn : Connect (.app (.lam k m a body) x) body [x]
  | pair : Connect (.split (.pack s x y) motive body) body [x,y]
  | family : bs[j]? = some b → p[j]? = some bits → bits.length = xs.length →
      Connect (.elim key p m bs (.intro key j xs))
        (openArm b (inputs key p m bs xs bits).length) (inputs key p m bs xs bits)

def splice (body : Expr) (fields : List Expr) := Yuta.Term.subst fields.reverse body
end Yuta.Closure
