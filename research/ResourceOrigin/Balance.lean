import research.ResourceOrigin.Arms
import research.ResourceOrigin.Choices

namespace Yuta.Origin
open Shape YutaUsage

/-- A claim survives a branch if its local paths and recursive ports
preserve every exact assertion made by the claim. Zero needs no recursion:
a recursive call applied to zero contributes zero. -/
def preserves (b : List Mode) (s : Shape) : Shape → Bool
  | empty => logical s == 0
  | hidden => (runtime s == 0) && keepOne logical b s
  | visible => keepOne logical b s && keepOne runtime b s
  | hiddenMany => runtime s == 0
  | other => true

def invariant (ps : Plans) (i : Nat) (x : Shape) :=
  ∀ p ∈ ps, preserves p.1 (p.2 i) x = true

private theorem costs (bs : List Mode) :
    (bs.map fun b => runtime (ceiling (policy b))).sum ≤
      (bs.map fun b => logical (ceiling (policy b))).sum := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (by cases ceiling (policy b) <;> decide) ih

private theorem conflict (ps : Plans) (i : Nat)
    (r : ps.all (fun p => runtime (p.2 i) == 0) = true)
    (h : ps.all (fun p => keepOne logical p.1 (p.2 i) && keepOne runtime p.1 (p.2 i)) = true) :
    ps.all (fun p => logical (p.2 i) == 0) = true := by
  simp only [List.all_eq_true,Bool.and_eq_true,keepOne,keepWith,beq_iff_eq] at *
  intro p m
  have l := costs p.1
  obtain ⟨a,b⟩ := h p m
  have z := r p m
  omega

private theorem below0 (t) : Below empty t := ⟨t,onto t⟩
private theorem belowSelf (t) : Below t t := ⟨empty,by
  unfold add; rw [show rep empty = [] from rfl,List.append_nil,onto]⟩
private theorem belowTop (t) : Below t other := ⟨other,by cases t <;> rfl⟩

theorem leastBalance (ps : Plans) (i : Nat) :
    invariant ps i (spend ps i) ∧ ∀ t, invariant ps i t → Below (spend ps i) t := by
  unfold spend spendWith
  by_cases z : ps.all (fun p => logical (p.2 i) == 0) = true
  · rw [ite_eq_left z]
    exact ⟨List.all_eq_true.mp z,fun t _ => below0 t⟩
  rw [ite_eq_right z]
  by_cases r : ps.all (fun p => runtime (p.2 i) == 0) = true
  · rw [ite_eq_left r]
    have nv : ¬ invariant ps i visible := fun h => z (conflict ps i r (List.all_eq_true.mpr h))
    by_cases l : ps.all (fun p => keepOne logical p.1 (p.2 i)) = true
    · rw [ite_eq_left l]
      refine ⟨fun p m => Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp r p m,List.all_eq_true.mp l p m⟩,?_⟩
      rintro (_|_|_|_|_) h
      · exact (z (List.all_eq_true.mpr h)).elim
      · exact belowSelf _
      · exact (nv h).elim
      · exact ⟨hidden,rfl⟩
      · exact belowTop _
    · rw [ite_eq_right l]
      refine ⟨List.all_eq_true.mp r,?_⟩
      rintro (_|_|_|_|_) h
      · exact (z (List.all_eq_true.mpr h)).elim
      · exact (l (List.all_eq_true.mpr (fun p m => (Bool.and_eq_true_iff.mp (h p m)).2))).elim
      · exact (nv h).elim
      · exact belowSelf _
      · exact belowTop _
  · rw [ite_eq_right r]
    have restrict (t) (h : invariant ps i t) : t = visible ∨ t = other := by
      cases t with
      | empty => exact (z (List.all_eq_true.mpr h)).elim
      | hidden => exact (r (List.all_eq_true.mpr (fun p m => (Bool.and_eq_true_iff.mp (h p m)).1))).elim
      | hiddenMany => exact (r (List.all_eq_true.mpr h)).elim
      | visible => exact .inl rfl
      | other => exact .inr rfl
    split
    next e =>
      refine ⟨List.all_eq_true.mp e,fun t h => ?_⟩
      rcases restrict t h with rfl|rfl
      · exact belowSelf _
      · exact belowTop _
    next e =>
      refine ⟨fun _ _ => rfl,fun t h => ?_⟩
      rcases restrict t h with rfl|rfl
      · exact (e (List.all_eq_true.mpr h)).elim
      · exact belowSelf _

/-- Opposite errors: max loses a missing use, adding loses exclusivity. -/
def leaf (s : Shape) : List Mode × Origin.Row := ([],fun _ => s)
theorem alternatives :
    spend [leaf empty,leaf visible] 0 = other ∧
    spend [leaf visible,leaf visible] 0 = visible ∧
    add visible visible = other := by decide

end Yuta.Origin
