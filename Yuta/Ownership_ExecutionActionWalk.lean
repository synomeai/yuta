import Yuta.Kernel_Action
import Yuta.Kernel_Consumption

namespace Yuta.Admission.Actions
open Yuta.Term Yuta.Metatheory Expr Yuta.Typing
variable {D : Fams} {S : Scope}

variable {t : Expr}

/-- A logical observation of either liveness mode, including failed checks.
An executable call needs only the live mode. -/
def transition (w : Yuta.Admission.Walk D S t) (live : Bool) :=
  (w.bill live).map Action.draw

theorem transition_iff (w : Yuta.Admission.Walk D S t) (live : Bool) (x : Action) :
    transition w live = some x ↔ Has D.sig S.ctx (S.at_ t) ∧ Admit D S live t x.den := by
  cases w with
  | no bad => exact iff_of_false nofun (fun h => bad ⟨h.1,live,_,h.2⟩)
  | yes g =>
    rw [and_iff_right g.has]
    simpa only [transition,Walk.bill,Option.map_map] using (g.use live).action_iff x

/-- Even different implementations of the decision procedure must agree on
the whole state change, including all nonzero incoming charges. -/
theorem independent (w v : Yuta.Admission.Walk D S t) (live : Bool) :
    transition w live = transition v live := by
  apply Option.ext
  intro x
  rw [transition_iff,transition_iff]

/-- An action is an observation of the bill already issued by the kernel. -/
theorem unique {α : Type} (r : Issued D S t α) (w : Yuta.Admission.Walk D S t) :
    transition w true = some r.cost.action :=
  (transition_iff ..).mpr ⟨⟨_,r.typed⟩,by rw [Sparse.action,Action.drawDen]; exact r.admit⟩

theorem decomposition {α : Type} (r : Issued D S t α) :
    let x := Action.draw (r.consume.elim Yuta.Metatheory.zero delta)
    let y := Action.draw r.remaining
    r.cost.action = x.add y ∧ r.cost.action = y.add x := by
  simp only [Sparse.action,Action.split_iff,Action.drawDen]
  exact ⟨r.partition,r.partition.trans (plusComm _ _)⟩

def Action.batch : List Action → Action
  | [] => .none
  | x::xs => x.add (batch xs)

theorem Action.order {xs ys : List Action} (p : xs.Perm ys) :
    (batch xs).den = (batch ys).den := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [batch,denAdd,ih]
  | swap x y xs =>
    simp only [batch,denAdd,← plusAssoc]
    rw [plusComm y.den x.den]
  | trans _ _ h k => exact h.trans k

theorem Action.schedule {xs ys : List Action} (p : xs.Perm ys) (i : Nat) (n : Count) :
    (batch xs).run i n = (batch ys).run i n := by
  rw [(batch xs).shift,(batch ys).shift]
  exact congrArg (fun u : Uses => u i + n) (order p)

#print axioms independent
#print axioms decomposition
#print axioms unique
#print axioms Action.schedule
end Yuta.Admission.Actions
