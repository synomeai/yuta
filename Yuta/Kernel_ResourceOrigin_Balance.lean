import Yuta.Kernel_ResourceOrigin_Choices

/-! Single-slot branch tests. Zero is preserved if no arm introduces a
path. A proposed singleton must survive every local expansion, including
the recursive holes. Failure of both tests is not a dynamic path count. -/
namespace Yuta.Origin
open Yuta.Term Yuta.Metatheory YutaUsage Shape

abbrev Plans := List (List Grant × Origin.Row)
def plans (ps : Bills) : Plans := ps.map fun p => (p.1,proj p.2)
def logical : Shape → Nat
  | empty => 0
  | hidden | visible => 1
  | hiddenMany | other => 2
def runtime : Shape → Nat
  | empty | hidden | hiddenMany => 0
  | visible => 1
  | other => 2

def keepOne (read : Shape → Nat) (bs : List Grant) (s : Shape) :=
  read s + (bs.map fun b => read (ceiling (policy b))).sum == 1

def spend (ps : Plans) : Origin.Row := fun i =>
  if ps.all (fun p => logical (p.2 i) == 0) then empty
  else if ps.all (fun p => runtime (p.2 i) == 0) then
    if ps.all (fun p => keepOne logical p.1 (p.2 i)) then hidden else hiddenMany
  else if ps.all (fun p => keepOne logical p.1 (p.2 i) && keepOne runtime p.1 (p.2 i))
    then visible else other

-- A mixed port contributes two logical paths. Its runtime count is
-- forgotten only when the logical singleton test already fails.
private theorem desc (bs : List Grant) :
    (bs.map fun b => logical (ceiling (policy b))).sum = descentCost bs 0 ∧
    (descentCost bs 0 ≤ 1 →
      (bs.map fun b => runtime (ceiling (policy b))).sum = descentCost bs 1) := by
  induction bs with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons b bs ih =>
    simp only [descentCost,List.map_cons,List.sum_cons] at *
    rw [ih.1]
    constructor
    · rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    intro h
    rw [ih.2 (by omega)]
    rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try rfl
    change 2 + _ ≤ 1 at h
    omega

private theorem count (x : D) : logical (forget x) = rank (x.get 0) ∧
    (runtime (forget x) == 0) = (x.get 1 == 0) ∧
    (logical (forget x) == 0) = (x.get 0 == 0) := by
  rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem joint (x : D) (bs : List Grant) :
    (keepOne logical bs (forget x) && keepOne runtime bs (forget x)) =
    ((rank (x.get 0) + descentCost bs 0 == 1) && (rank (x.get 1) + descentCost bs 1 == 1)) := by
  simp only [keepOne,(desc bs).1]
  by_cases h : descentCost bs 0 ≤ 1
  case neg =>
    have k (n : Nat) : (n + descentCost bs 0 == 1) = false := by simp; omega
    rw [k,k]; rfl
  rw [(desc bs).2 h]
  rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;> try rfl
  have k (n : Nat) : (2 + n == 1) = false := by simp; omega
  change ((2 + _ == 1) && _) = ((2 + _ == 1) && _)
  rw [k]; rfl

private theorem allBoth {α : Type} (xs : List α) (p q : α → Bool) :
    xs.all (fun x => p x && q x) = (xs.all p && xs.all q) := by
  rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, Bool.and_eq_true, forall_and]

private def grade (a b : Bool) : Q := if a then 0 else if b then 1 else .many
private def combine (l r : Q) : D :=
  if h : rank r ≤ rank l then pair l r h else top

private theorem finish (a b c d : Bool) (h : a = true → b = true) :
    forget (combine (grade a c) (grade b d)) =
    (if a then empty else if b then (if c then hidden else hiddenMany)
      else if c && d then visible else other) := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | exact (Bool.false_ne_true (h rfl)).elim

theorem branch (ps : Bills) : proj (Yuta.Admission.spent ps) = spend (plans ps) := by
  funext i
  have single (bs : List Grant) (x : D) :
      keepOne logical bs (forget x) = (rank (x.get 0) + descentCost bs 0 == 1) := by
    rw [keepOne,(count _).1,(desc bs).1]
  have ordered : ps.all (fun p => (p.2 i).get 0 == 0) = true →
      ps.all (fun p => (p.2 i).get 1 == 0) = true := by
    simp only [List.all_eq_true,beq_iff_eq]
    intro h p m
    exact Classical.byContradiction fun ne =>
      Q.nonzero ((p.2 i).ordered 0 1 (by decide)) ne (h p m)
  simp only [proj,Admission.spent,charge,cost,spend,plans,List.all_map,Function.comp_def,
    joint]
  simp only [allBoth,single,(count _).2.1,(count _).2.2]
  exact finish _ _ _ _ ordered

/-- A claim survives a branch if its local paths and recursive ports
preserve every exact assertion made by the claim. Zero needs no recursion:
a recursive call applied to zero contributes zero. -/
def preserves (b : List Grant) (s : Shape) : Shape → Bool
  | empty => logical s == 0
  | hidden => (runtime s == 0) && keepOne logical b s
  | visible => keepOne logical b s && keepOne runtime b s
  | hiddenMany => runtime s == 0
  | other => true

def invariant (ps : Plans) (i : Nat) (x : Shape) :=
  ∀ p ∈ ps, preserves p.1 (p.2 i) x = true

private theorem costs (bs : List Grant) :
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
  simp only [List.all_eq_true,Bool.and_eq_true,keepOne,beq_iff_eq] at *
  intro p m
  have l := costs p.1
  obtain ⟨a,b⟩ := h p m
  have z := r p m
  omega

private theorem below0 (t) : Below empty t := ⟨t,onto t⟩
private theorem belowTop (t) : Below t other := ⟨other,by cases t <;> rfl⟩

theorem leastBalance (ps : Plans) (i : Nat) :
    invariant ps i (spend ps i) ∧ ∀ t, invariant ps i t → Below (spend ps i) t := by
  unfold spend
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
      · exact Below.refl _
      · exact (nv h).elim
      · exact ⟨hidden,rfl⟩
      · exact belowTop _
    · rw [ite_eq_right l]
      refine ⟨List.all_eq_true.mp r,?_⟩
      rintro (_|_|_|_|_) h
      · exact (z (List.all_eq_true.mpr h)).elim
      · exact (l (List.all_eq_true.mpr (fun p m => (Bool.and_eq_true_iff.mp (h p m)).2))).elim
      · exact (nv h).elim
      · exact Below.refl _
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
      · exact Below.refl _
      · exact belowTop _
    next e =>
      refine ⟨fun _ _ => rfl,fun t h => ?_⟩
      rcases restrict t h with rfl|rfl
      · exact (e (List.all_eq_true.mpr h)).elim
      · exact Below.refl _

/-- Opposite errors: max loses a missing use, adding loses exclusivity. -/
theorem alternatives :
    let leaf := fun s : Shape => (([] : List Grant),fun _ : Nat => s)
    spend [leaf empty,leaf visible] 0 = other ∧
    spend [leaf visible,leaf visible] 0 = visible ∧
    add visible visible = other := by decide

end Yuta.Origin
