import research.Right.Flip5
import research.Right.Input5
import Yuta.Surface.CallPath

namespace Right
open Surface Surface.Reread UK2 UK3 OneContext.Moves
open Kept3
open Waiting3.Example (N A z nm)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace Input5
open Argument4

theorem excluded : ∃ η, Good names η s context stored ∧
    Checked s (Now s (· = η) names context stored) names stored bad N ∧
    ¬ CheckedPath s context 65 (· = η) names stored bad := by
  obtain ⟨η,g,j,fail,_⟩ := notEnough
  refine ⟨η,g,j,fun path => ?_⟩
  have dom : Domains s (· = η) names context stored bad := (path bad (by cbv) (by cbv)).1
  let w := stored.waiting.head (by decide)
  exact fail (dom (f := w) .head (by cbv)
    (k := .many) (b := reuse) (A := void) (B := N) (by cbv)).toIs
#print axioms excluded
end Input5

namespace Flip5

theorem here {k x n} (h : Focus k x n callZ) :
    k = waitName 0 ∧ x = z ∧ n = 0 := by
  cases h with
  | head => exact ⟨rfl,rfl,rfl⟩
  | app h => cases h

def slot := table.waiting.head (by decide)

theorem hit : table.waiting.find? (·.name == waitName 0) = some slot := by cbv
theorem ty : settle slot.type env table = .ok (A,table) := by cbv
theorem calledYes : called 62 slot z env table = .ok (yes,table) := by cbv
theorem onYes : goesOn 63 callZ env table = .ok (some yes,table) := by cbv

theorem positive :
    ∃ η, Good allowed η s env table ∧
      Checked s (Now s (· = η) allowed env table) allowed table callZ N ∧
      CheckedPath s env 64 (· = η) allowed table callZ := by
  obtain ⟨η,e,g,h,j⟩ := interpret (u := flip) (fun _ => by simp [flip,N,z,yes,UK3.up]) flipValue
  have agree : Agree η callZ yes := by
    apply Agree.of
    apply UK3.Star.join
    apply UK3.Compute.star (n := 100)
    simp [callZ,h,z,yes,Reread.SigMap.act,e.fam,θ]
    cbv
  refine ⟨η,g,j,?_⟩
  intro u eq _
  have settled : settleIn env.w.defs table.facts callZ = .ok callZ := by cbv
  cases settled.symm.trans eq
  refine ⟨?_,?_,?_⟩
  · intro key x f depth focus found k b a B pi
    obtain ⟨rfl,rfl,rfl⟩ := here focus
    cases hit.symm.trans found
    cases ty.symm.trans pi
    refine .kernel ⟨⟨trivial,trivial,?_⟩,noType⟩
    rintro ξ ⟨eq,_⟩
    subst ξ
    simpa [N,z,Reread.SigMap.act,e.fam,θ] using zv
  · intro key x f depth i focus fuel found k b a B pi arg
    obtain ⟨rfl,rfl,rfl⟩ := here focus
    cases hit.symm.trans found
    have : i = 62 := by change 63 = i+1+0 at fuel; omega
    subst i
    refine ⟨fun r d ok => ?_,fun _ _ _ q => ?_,fun _ q => ?_⟩
    · cases calledYes.symm.trans ok
      exact ⟨allowed,.refl _ _,state.toMade,trivial,fun ξ g' p =>
        ⟨ξ,.refl _ _,g',by cases p; exact agree⟩⟩
    · rw [calledYes] at q; cases q
    · rw [calledYes] at q; cases q
  · intro y d M run _ _
    cases onYes.symm.trans run
    intro v eq w
    have settled : settleIn env.w.defs table.facts yes = .ok yes := by cbv
    cases settled.symm.trans eq
    exact (Bool.false_ne_true ((show UK3.mentions (table.waiting.map (·.name)).contains yes = false by cbv).symm.trans w)).elim

theorem rereadFlip :
    ∃ η, Good allowed η s env table ∧ ValueIs s (· = η) allowed env table N (reached 64 callZ) := by
  obtain ⟨η,g,j,path⟩ := positive
  exact ⟨η,g,reachedChecked state.toMade j.toIs path⟩

#print axioms positive
#print axioms rereadFlip
end Flip5
end Right
