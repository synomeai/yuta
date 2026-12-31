import Yuta.Kernel.Action
import Yuta.Surface.Direct

namespace Yuta.Admission.Actions
open Yuta.Term Yuta.Metatheory Expr Yuta.Typing
variable {D : Fams} {S : Scope}

open Surface.Machine
variable {t a : Expr}

/-- A logical observation of either liveness mode, including failed checks.
The executable path below only requests the mode needed at the root. -/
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

/-- Keep the original kernel result, including its delayed output. -/
structure Issuance (D : Fams) (S : Scope) (t a : Expr) where
  issued : Yuta.Admission.Issued D S t
  annotation : TypeOf D.sig S.ctx (S.at_ a)
  shown : ∃ u, Admit D S false a u
  typed : Types D.sig S.ctx (S.at_ t) (S.at_ a)

namespace Issuance
def action (r : Issuance D S t a) := Action.draw r.issued.cost.den
def output (r : Issuance D S t a) := r.issued.output
theorem valid (r : Issuance D S t a) : TermOK D S t a r.action.den := by
  rw [action,Action.drawDen]
  exact ⟨r.typed,r.issued.admit,r.issued.budget⟩

/-- The operand and the residual context compose in either order, on
arbitrary incoming states. This does not reorder dependent machine code. -/
theorem decomposition (r : Issuance D S t a) :
    let x := Action.draw (r.issued.consume.elim Yuta.Metatheory.zero delta)
    let y := Action.draw r.issued.remaining
    r.action = x.add y ∧ r.action = y.add x := by
  simp only [action,Action.split_iff,Action.drawDen]
  exact ⟨r.issued.partition,r.issued.partition.trans (plusComm _ _)⟩
end Issuance

/-- Attach only erased annotation evidence to the production check. -/
def check (ok : Ready D.sig) (n : Known D S) (t a : Expr) : Option (Issuance D S t a) :=
  match e : Direct.checked ok n t a with
  | none => none
  | some q =>
    have h := (Direct.checked_iff ok n t a).mp (by rw [e]; rfl)
    some ⟨q,h.1,h.2.1,h.2.2.choose_spec.typed⟩

theorem Issuance.original (r : Issuance D S t a) (w : Yuta.Admission.Walk D S t) :
    w.bill true = some r.action.den :=
  w.bill_iff.mpr ⟨⟨_,r.valid.typed⟩,r.valid.admit⟩

theorem Issuance.unique (r : Issuance D S t a) (w : Yuta.Admission.Walk D S t) :
    transition w true = some r.action :=
  (transition_iff ..).mpr ⟨⟨_,r.valid.typed⟩,r.valid.admit⟩

def accepts (ok : Ready D.sig) (n : Known D S) (t a : Expr) :=
  (check ok n t a).isSome

theorem spec (ok : Ready D.sig) (n : Known D S) (t a : Expr) :
    accepts ok n t a = true ↔ CheckedTerm D S t a := by
  rw [← Direct.checked_iff ok n t a]
  unfold accepts check
  split <;> simp_all

theorem sameAcceptance (ok : Ready D.sig) (n : Known D S) (t a : Expr) :
    accepts ok n t a = @decide (CheckedTerm D S t a) (termR ok n t a) := by
  letI := termR ok n t a
  exact Bool.eq_iff_iff.mpr ((spec ok n t a).trans (decide_eq_true_iff).symm)

#print axioms independent
#print axioms Issuance.decomposition
#print axioms Issuance.unique
#print axioms sameAcceptance
end Yuta.Admission.Actions

