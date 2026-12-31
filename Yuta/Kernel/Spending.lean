import Yuta.Kernel.Terms
import Yuta.Kernel.Linear
import Yuta.Kernel.Environment
import Yuta.Kernel.Iota
namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (Grant Fits Calls)

variable {d : Env} {n : Nat}

def bills (plans : BranchPlans) : Bills := plans.map fun p => (p.1,p.2.use)

/-- The checker's charge is such a total. -/
theorem chargeBill (plans : BranchPlans) : Bill (bills plans) (charge plans) := by
  intro i c
  refine ⟨?_,fun one => ?_⟩
  · rintro ⟨p,mem⟩
    obtain ⟨⟨ms,q⟩,m,rfl⟩ := List.mem_map.mp mem
    exact (captureCost m i c).2
  · have k : cost plans i c = 1 := by
      simp only [charge] at one
      split at one
      · match c with | 0 | 1 => exact one
      · match c with | 0 | 1 => contradiction
    unfold cost at k
    split at k
    · contradiction
    · rename_i some
      obtain ⟨⟨ms,q⟩,mem,ne⟩ : ∃ p ∈ plans, ¬ ((p.2.use i).get c == 0) = true := by
        refine Classical.byContradiction fun no => some (List.all_eq_true.mpr fun p mem => ?_)
        exact Classical.byContradiction fun h => no ⟨p,mem,h⟩
      split at k
      · rename_i all
        have e := eq_of_beq (List.all_eq_true.mp all _ mem)
        refine ⟨⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩⟩,?_⟩
        simp only at e ne ⊢
        revert e ne
        generalize (q.use i).get c = z
        cases z
        · intro ne; exact (ne rfl).elim
        · intros; rfl
        · intro _ e; simp only [YutaUsage.rank] at e; omega
      · contradiction

theorem closed {b l u v} (h : Binder.close ⟨b,l⟩ true u = .ok v) : Fits b u := by
  by_cases t : Fits b u
  · exact t
  · simp [Binder.close,t,throw] at h

def capLoop (u : Uses) (xs : List (Binder × Nat)) : E PUnit :=
  forIn xs PUnit.unit fun z _ => do
    unless z.1.mode.weight.get 0 == .many || (u (z.2+1)).get 0 == 0 do throw "capture"
    pure (ForInStep.yield PUnit.unit)

theorem loopOK {u xs v} (ok : capLoop u xs = .ok v) :
    ∀ z ∈ xs, z.1.mode.weight.get 0 = .many ∨ (u (z.2+1)).get 0 = 0 := by
  unfold capLoop at ok
  refine rowLoop ok _ ?_
  intro z _ r step
  simp only at step
  split at step
  · rename_i h
    simp at h
    cases step
    exact ⟨h,_,rfl⟩
  · contradiction

theorem captureLoop {u : Uses} {xs : List (Entry × Nat)} {v}
    (ok : (forIn xs PUnit.unit fun (x : Entry × Nat) _ => do
      let r := u x.2
      if (r.get 0 != 0) = true then do
        unless (x.1.binding.mode.weight.get 0 == .many) = true do throw "global capture"
        x.1.binding.close true r
        pure (ForInStep.yield PUnit.unit)
      else pure (ForInStep.yield PUnit.unit) : E PUnit) = .ok v) :
    ∀ z ∈ xs, (u z.2).get 0 ≠ 0 →
      z.1.binding.mode.weight.get 0 = .many ∧ Fits z.1.binding.mode (u z.2) := by
  apply rowLoop ok
  intro z init result step
  cases init
  by_cases unused : (u z.2).get 0 = 0
  · simp [unused] at step
    exact ⟨fun used => (used unused).elim,_,(pureOK.mp step).symm⟩
  by_cases many : z.1.binding.mode.weight.get 0 = .many
  · simp only [bne_iff_ne,ne_eq,unused,not_false_eq_true,ite_true,many,beq_self_eq_true,bindOK,pureOK] at step
    obtain ⟨_,fits,eq⟩ := step
    exact ⟨fun _ => ⟨many,closed fits⟩,_,eq.symm⟩
  · simp [unused,many,throw] at step
    contradiction

end Yuta.Metatheory
