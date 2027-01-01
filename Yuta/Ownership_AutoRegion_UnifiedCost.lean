import Yuta.Ownership_AutoRegion_Unified
import Yuta.Ownership_AutoRegion_DeforestCost

/-! Each fused row removes exactly one constructor occurrence. Counting
uses the original bodies once each, not all their external call sites. -/
namespace AutoRegion.Cut
open Surface.Machine Fusion Deforest

theorem nestCost (n b) : boxes (nest n b) = boxes b := by
  induction n <;> simp_all [nest,boxes]

theorem refsCost (n) : ((refs n).map boxes).sum = 0 := by
  induction n <;> simp_all [refs,boxes]

theorem forkCost {d l j ps qs a b c} (p : forks d l j ps qs a b = some c) :
    boxes c + 1 = boxes a + boxes b := by
  unfold forks at p
  split at p <;> try contradiction
  simp [Option.bind_eq_some_iff] at p
  obtain ⟨out,e,p⟩ := p
  cases out <;> try contradiction
  simp [Option.bind_eq_some_iff] at p
  obtain ⟨body,h,⟨_,eq⟩,f,ren,rfl⟩ := p
  rw [stripOK e,stripOK h,refsOK eq,nestCost,nestCost,nestCost,moveCost ren]
  simp [boxes,refsCost,Nat.add_comm]

theorem rowCost {d i l j ps qs a b c} (p : combine d i l j ps qs a b = some c) :
    boxes c + 1 = boxes a + boxes b := by
  unfold combine at p
  split at p
  · simp [Option.bind_eq_some_iff] at p
    obtain ⟨_,_,mf,_,mb,rfl⟩ := p
    simp [boxes,bindCost,moveCost mf,moveCost mb]; omega
  · rename_i r _ _ _ u
    cases r
    · simp [Option.bind_eq_some_iff] at p
      obtain ⟨_,_,mf,_,mb,rfl⟩ := p
      simp [boxes,stepArm,bindCost,moveCost mf,moveCost mb]; omega
    · cases u <;> try contradiction
      simp [Option.bind_eq_some_iff] at p
      obtain ⟨_,_,mf,_,mb,rfl⟩ := p
      simp [boxes,stepArm,bindCost,moveCost mf,moveCost mb]; omega
  · exact forkCost p

theorem rowsCost {d i l j ps qs as bs cs} (h : rows d i l j ps qs as bs = some cs) :
    (cs.map boxes).sum + ps.length = (as.map boxes).sum + (bs.map boxes).sum := by
  induction ps generalizing j qs as bs cs with
  | nil =>
    cases qs <;> cases as <;> cases bs <;> try contradiction
    simp [rows] at h; subst cs; rfl
  | cons p ps ih =>
    cases qs <;> cases as <;> cases bs <;> try contradiction
    simp [rows,Option.bind_eq_some_iff] at h
    obtain ⟨_,m,_,s,rfl⟩ := h
    have := rowCost m
    have := ih s
    simp only [List.map_cons,List.sum_cons,List.length_cons]; omega

theorem sites {d tab c out} (p : Cut.candidate d tab 1 c = some out) :
    ∃ i l ps as consumer, c = pipe i l ∧
      tab[i]? = some (some (.fn (.elim ps as (.slot 0)))) ∧ tab[l]? = some (some consumer) ∧
      boxes out + ps.length = boxes (.fn (.elim ps as (.slot 0))) + boxes consumer := by
  unfold Cut.candidate at p
  split at p <;> try contradiction
  simp [Option.bind_eq_some_iff] at p
  obtain ⟨a,ha,p⟩ := p
  split at p <;> try contradiction
  simp [Option.bind_eq_some_iff] at p
  obtain ⟨b,hb,p⟩ := p
  split at p <;> try contradiction
  simp [Option.bind_eq_some_iff] at p
  obtain ⟨cs,h,rfl⟩ := p
  refine ⟨_,_,_,_,_,rfl,Option.join_eq_some_iff.mp ha,Option.join_eq_some_iff.mp hb,?_⟩
  simpa only [boxes,Nat.zero_add] using rowsCost h

#print axioms sites
end AutoRegion.Cut
