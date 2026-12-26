import Yuta.Kernel.Parameters.Audit
import Yuta.Kernel.Parameters.Infer
import research.kernel.M1.FamilyAudit
import research.kernel.Parameters.Sound

/-! The declarations of a column, checked by the one walk. `Good` says what
each kind of declaration must satisfy, `push_iff` that the checker decides
it, and `Built.declared` that the column then has the metatheory. -/
namespace Param
open UK2 Expr
open UK3 hiding avoids
open YutaUsage (Mode Calls)
open M1.Total (avoids earlier both allR Real Rule require nf reaches StableForm stableOfSettled stableUnique)
open M1.Total.Real

/-! ## The declarations of a column -/

section
variable {c : Column} {g : Ctx}

/-! ## A term in a context -/

def RequestOK (c : Column) (q : Request) (t : Expr) :=
  FrameOK c q.ctx ∧ TypeOK c (c.ctx q.ctx) q.expected ∧
  Types c.sig (c.ctx q.ctx) (c.view.act t) (c.view.act q.expected) ∧
  ∃ u, Allow c (c.ctx q.ctx) true t u ∧ InBudget (resources c (c.ctx q.ctx)) u

def requestR (v : c.Ready) (q : Request) (t : Expr) : Decidable (RequestOK c q t) :=
  both (frameR v q.ctx) fun f => both (typeR v f.formed q.expected) fun ty =>
  let r := walk v f.formed t
  both (match against v.sig f.formed ty.1 r.ans with
      | .isTrue j => .isTrue (r.eq ▸ j)
      | .isFalse bad => .isFalse (r.eq ▸ bad))
    fun j => satisfies (r.use (by rw [r.eq]; exact ⟨_,j⟩) _) fun u => by unfold InBudget; infer_instance

end
end Param
