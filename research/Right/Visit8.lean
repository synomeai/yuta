import Yuta.Surface.FromRuns
import research.Right.Empty7

/-! A real request with a nonempty table. The choice of branch may depend
on the input. No branch assumes that the slot denotes the identity. -/
namespace Right.Visit8
open Surface Surface.Reread Surface.Reread.Judgement UK2 UK3 OneContext.Moves
open Surface.Reread.Derivation (tagShape)
open Waiting3.Example (N z)
open Request5 (v tag L frame)
open Retry6 (work target slot kept marks interp atValue)
open Kept3 (s)

theorem start {u} (sh : Shut u) (j : El s.fams u N) : Here s marks L (interp u) v frame := by
  refine ⟨Retry6.made,Retry6.good sh j,?_⟩
  have h := Empty7.here.marked.on (θ' := interp u) rfl
  exact ⟨h.names,h.same,h.once,h.eq,h.data,h.known⟩

theorem keptOrigin : Origin [] slot := by
  have tr : Tracks (work target) := trackSame {} "run" Retry6.src N target
  have history : Trail [] [slot] := tr.stopped (Retry6.asks target) .start
  cases history with
  | push _ reg => exact reg

theorem selected {u} (sh : Shut u) (j : El s.fams u N) :
    ∃ c Φ, AtRetry s marks v (work target) frame L (interp u) c Φ ∧
      c.waiting = [slot] ∧ Covered (work target) v c := by
  have h := start sh j
  have tr : Tracks (work target) := trackSame {} "run" Retry6.src N target
  have init := AtRetry.initial (x := work target) h (by rfl)
  have typed : TypedRequest s marks v L (interp u) frame tag N :=
    ⟨frame,L,interp u,rfl,fun _ i => i,.refl _ _,h,.inr rfl,trivial,h.good.vars _ (.head _)⟩
  have fine : ∀ y ∈ [tagShape tag "N" 0,tagShape tag "N" 1],
      y v kept = .error .impossible ∨ ∃ z, y v kept = .ok ((),z) := by
    intro y mem
    rcases List.mem_cons.mp mem with rfl|i
    · exact .inr ⟨atValue z,rfl⟩
    · cases List.mem_singleton.mp i
      exact .inr ⟨atValue Flip5.yes,rfl⟩
  obtain ⟨_,⟨y,i,d,q,r⟩,_⟩ :=
    init.opened Kept3.declared rfl tr (Retry6.asks target) typed Retry6.plan fine init.valid
  exact ⟨_,_,r,(shapesSteady Retry6.plan y i v kept _ _ q).1,
    (r.visit.complete rfl Retry6.run).1⟩

#print axioms keptOrigin
#print axioms selected
end Right.Visit8
