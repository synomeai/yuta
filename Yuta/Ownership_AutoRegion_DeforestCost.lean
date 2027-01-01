import Yuta.Ownership_AutoRegion_Deforest
import Yuta.Ownership_AutoRegion_FusionCost

/-! Exact static construction count for a successful fusion. Compare the two
original bodies with the single worker, independently of library sharing. -/
namespace AutoRegion.Deforest
open Surface.Machine Fusion

theorem sameFields {f : Code → Option Code} {xs ys : List Code} (p : xs.mapM f = some ys)
    (h : ∀ x y, f x = some y → boxes y = boxes x) : ys.map boxes = xs.map boxes := by
  induction xs generalizing ys with
  | nil => simp at p; subst ys; rfl
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at p
    obtain ⟨y,a,z,b,rfl⟩ := p
    simp [h x y a,ih b]

theorem moveCost {ρ t c b} (p : move ρ t c = some b) : boxes b = boxes c := by
  induction t generalizing c b with
  | zero => contradiction
  | succ t ih =>
    cases c with
    | slot =>
      simp [move,Option.bind_eq_some_iff] at p
      obtain ⟨_,_,rfl⟩ := p
      simp [boxes]
    | absent => simp [move] at p; subst b; rfl
    | node =>
      simp [move,Option.bind_eq_some_iff] at p
      obtain ⟨ys,m,rfl⟩ := p
      simp [boxes,sameFields m (fun _ _ eq => ih eq)]
    | pair | call =>
      simp [move,Option.bind_eq_some_iff] at p
      obtain ⟨_,a,_,b,rfl⟩ := p
      simp [boxes,ih a,ih b]
    | elim =>
      simp [move,Option.bind_eq_some_iff] at p
      obtain ⟨_,_,m,_,q,rfl⟩ := p
      simp [boxes,sameFields m (fun _ _ eq => ih eq),ih q]
    | _ => contradiction

theorem loopCost (r z b) : boxes (.fn (loop r z b)) = boxes z + boxes b := by
  cases r <;> simp [loop,arms,boxes]

theorem bindCost (f b) : boxes (bindHead f b) = boxes b + boxes f := by
  unfold bindHead
  split <;> simp [boxes]

theorem twoSites {d tab c out} (p : candidate d tab 1 c = some out) :
    ∃ i j producer consumer, c = pipe i j ∧
      tab[i]? = some (some producer) ∧ tab[j]? = some (some consumer) ∧
      boxes out + 2 = boxes producer + boxes consumer := by
  unfold candidate at p
  split at p <;> try contradiction
  simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at p
  obtain ⟨a,ha,b,hb,⟨k,f⟩,m,⟨r,z,u⟩,q,z',base,f',head,b',step,rfl⟩ := p
  refine ⟨_,_,_,_,rfl,Option.join_eq_some_iff.mp ha,Option.join_eq_some_iff.mp hb,?_⟩
  rw [mapOK m,foldOK q,loopCost,loopCost,loopCost,bindCost,moveCost base,moveCost head,moveCost step]
  simp [start,push,boxes]
  omega

#print axioms twoSites
end AutoRegion.Deforest
