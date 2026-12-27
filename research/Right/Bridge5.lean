import research.Right.Ready5
import Yuta.Surface.Calm

namespace Right.Bridge5
open Surface Surface.Reread UK2 UK3 OneContext.Moves
open Kept3
open Waiting3.Example (N A z nm)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem globalMem {d Γ k a} (j : Judges d Γ (.global k) a) :
    ∃ e ∈ d.globals, e.name = k := by
  generalize eq : Expr.global k = u at j
  induction j using Judges.rec (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ => True) with
  | global mem name =>
    cases eq
    exact ⟨_,List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem),name⟩
  | conv _ _ ih => exact ih eq
  | _ => first | trivial | cases eq

theorem inputMem {s P L v c k a} (j : InCase s P L v c (.global k) a) :
    ∃ e ∈ c.env.globals, e.name = k := by
  generalize eq : Expr.global k = u at j
  induction j with
  | kernel j => cases eq; exact globalMem j.deriv
  | conv _ _ _ ih | settle _ _ _ ih => exact ih eq
  | app => cases eq

theorem missing (P) : ¬ Ready s P live etaView before := by
  intro m
  obtain ⟨e,i,name⟩ := inputMem (m.locals ("u",.global "u",A) (.head _)).typed
  cases List.mem_singleton.mp i
  exact (by decide : freshName 0 ≠ "u") name

theorem accepted : everywhere 256 (sameBody {} "test" (nm "u") A (.global "u"))
    etaView before = .ok ((),before) := by cbv

theorem noBridge : Made live etaView before ∧ Good live θ s etaView before ∧
    before.waiting = [] ∧ UK3.In live 0 (.global "u") ∧ UK3.In live 0 A ∧
    Ty s.fams (θ.act A) ∧ Rests s etaView (nm "u") A ∧
    (∀ P, ¬ Ready s P live etaView before) := by
  refine ⟨etaMade,etaGood,rfl,.inl Input5.plain,⟨trivial,trivial⟩,?_,Calm.rests rfl _ _,missing⟩
  simpa [A,N,Reread.SigMap.act,θ] using Flip5.arrow

#print axioms accepted
#print axioms noBridge
end Right.Bridge5
