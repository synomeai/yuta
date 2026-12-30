import Yuta.Kernel.OneContext.Action
import Yuta.Kernel.OneContext.UseSplit
import Yuta.Kernel.OneContext.Walk

/-! Direct eliminations consume a logical slot. This says nothing about
exclusive access to a physical address. No second walk is needed. -/
namespace OneContext
open UK2 UK3 Actions
variable {D : Fams} {S : Scope} {t a : Expr} {u : Uses}

theorem Good.action_iff (g : Good D S t) (live : Bool) (x : Actions.Action) :
    (g.use live).run.map Sparse.action = some x ↔ Admit D S live t x.den := by
  rw [← (g.use live).iff_run]
  cases (g.use live).run with
  | none => simp
  | some s => simp only [Option.map_some, Option.some.injEq, Sparse.action]
              exact ⟨fun h => by rw [← h,Action.drawDen],
                fun h => (congrArg Action.draw h).trans x.restore⟩

/-- The two usage channels left after the direct operand. -/
def Scope.remaining (S : Scope) (t : Expr) (u : Uses) : Uses :=
  fun j => if S.consume t = some j then 0 else u j

namespace TermOK

theorem consumption (r : TermOK D S t a u) {i} (hit : S.consume t = some i) :
    Last u i ∧ ∃ rest, u = plus (delta i) rest ∧ (rest i).get 1 = .none := by
  obtain ⟨subj,lin⟩ := Scope.consume_iff.mp hit
  have last := linearLast r.budget lin
  obtain ⟨rest,e⟩ := r.admit.useSplit subj
  exact ⟨last,rest,e,last.residual e⟩

theorem residual_iff (r : TermOK D S t a u) {i} (hit : S.consume t = some i) (v : Uses) :
    u = plus (delta i) v ↔ v = (S.remaining t u) := by
  have lin := (Scope.consume_iff.mp hit).2
  have paid : u i = 1 :=
    (r.budget i ⟨.pass .linear,.univ 0⟩ (by simp [Scope.frame,lin])).exact rfl
  constructor
  · intro e
    funext j
    by_cases eq : i = j
    · subst j
      rw [Scope.remaining,ite_eq_left hit]
      rw [e] at paid
      simp only [plus,delta,beq_self_eq_true,ite_true] at paid
      apply YutaUsage.Grade.ext
      intro c
      have h : (1 : YutaUsage.Q) + (v i).get c = 1 :=
        congrArg (fun x : YutaUsage.D => x.get c) paid
      change (v i).get c = 0
      revert h
      cases (v i).get c <;> decide
    · rw [Scope.remaining,e]
      simp [plus,delta,hit,eq,YutaUsage.Rig.za]
  · rintro rfl
    funext j
    by_cases eq : i = j
    · subst j; simp [Scope.remaining,hit,plus,delta,paid,plusNone]
    · simp [Scope.remaining,hit,plus,delta,eq,YutaUsage.Rig.za]

theorem partition (r : TermOK D S t a u) :
    u = plus ((S.consume t).elim UK3.zero delta) (S.remaining t u) := by
  cases h : S.consume t with
  | some i => exact (r.residual_iff h _).mpr rfl
  | none => funext j; simp [Scope.remaining,h,plus,UK3.zero,YutaUsage.Rig.za]
/-- The decomposition holds even when the incoming ledger is nonempty.
Commutativity here is only about charging, not running dependent code. -/
theorem actionPartition (r : TermOK D S t a u) :
    let first := Action.draw ((S.consume t).elim UK3.zero delta)
    let rest := Action.draw (S.remaining t u)
    Action.draw u = first.add rest ∧ Action.draw u = rest.add first := by
  dsimp only
  constructor <;> apply Action.ext <;>
    rw [Action.denAdd, Action.drawDen, Action.drawDen, Action.drawDen] <;>
    first | exact r.partition | exact r.partition.trans (plusComm _ _)

theorem actionResidual_iff (r : TermOK D S t a u) {i} (hit : S.consume t = some i) (x : Actions.Action) :
    Action.draw u = (Action.one i).add x ↔ x = Action.draw (S.remaining t u) := by
  constructor
  · intro e
    have h := congrArg Action.den e
    rw [Action.drawDen,Action.denAdd,Action.denOne] at h
    exact x.restore.symm.trans (congrArg Action.draw ((r.residual_iff hit _).mp h))
  · rintro rfl
    simpa only [hit,Option.elim,Action.one] using r.actionPartition.1

/-- The existing checker supplies the action and its decomposition,
including for terms accepted via the cached walk. -/
theorem checkedPartition (r : TermOK D S t a u) (g : Good D S t) :
    (g.use true).run.map Sparse.action =
      some ((Action.draw ((S.consume t).elim UK3.zero delta)).add
        (Action.draw (S.remaining t u))) := by
  rw [← r.actionPartition.1, g.action_iff, Action.drawDen]
  exact r.admit

end TermOK
end OneContext
