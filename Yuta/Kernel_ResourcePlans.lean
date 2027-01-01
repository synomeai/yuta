import Yuta.Kernel_Spending
import Yuta.Kernel_Budget
namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (Q Grant D rank)

/-- At an exact grade, payment implies the saturated bound.
At the top grade the bound is automatic. -/
theorem FitsArm.iff_saturated {r b q} :
    FitsArm r b q ↔ min 2 (rank b + r * rank q) ≤ rank q ∧
      (rank q ≤ 1 → rank b + r * rank q = rank q) := by
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  by_cases low : rank q ≤ 1
  · rw [h low]; exact Nat.min_le_right _ _
  · omega

theorem leastChannel (ps : BranchPlans) (i : Nat) (c : Fin 2) (q : Q)
    (ok : ∀ p ∈ ps, FitsArm (descentCost p.1 c) ((p.2.use i).get c) q) : rank (cost ps i c) ≤ rank q := by
  cases q with
  | none =>
    have all : ps.all (fun (_,b) => (b.use i).get c == 0) = true := by
      apply List.all_eq_true.mpr
      rintro ⟨ms,b⟩ mem
      exact beq_iff_eq.mpr (YutaUsage.rank_injective
        (Nat.le_antisymm (ok (ms,b) mem).le (Nat.zero_le _)))
    simp [cost,all,rank]
  | once =>
    have all : ps.all (fun (ms,b) => rank ((b.use i).get c) + descentCost ms c == 1) = true := by
      apply List.all_eq_true.mpr
      rintro ⟨ms,b⟩ mem
      have h := ok (ms,b) mem (by decide)
      simpa [rank] using h
    unfold cost
    rw [all]
    split <;> decide
  | many => cases cost ps i c <;> decide

theorem zeroRuntime (ps : BranchPlans) (i : Nat) (h : rank (cost ps i 0) = 0) :
    rank (cost ps i 1) = 0 := by
  unfold cost at h
  split at h
  · rename_i all
    have zero : ps.all (fun (_,b) => (b.use i).get 1 == 0) = true := by
      apply List.all_eq_true.mpr
      rintro ⟨ms,b⟩ mem
      have z : (b.use i).get 0 = 0 := eq_of_beq (List.all_eq_true.mp all (ms,b) mem)
      have le := (b.use i).ordered 0 1 (by decide)
      rw [z] at le
      exact beq_iff_eq.mpr (YutaUsage.rank_injective (Nat.le_antisymm le (Nat.zero_le _)))
    simp [cost,zero]
    rfl
  · split at h <;> contradiction

theorem leastCharge (ps : BranchPlans) (i : Nat) :
    (∀ p ∈ ps, ∀ c, FitsArm (descentCost p.1 c) ((p.2.use i).get c) ((charge ps i).get c)) ∧
    ∀ v : D, (∀ p ∈ ps, ∀ c, FitsArm (descentCost p.1 c) ((p.2.use i).get c) (v.get c)) →
      ∀ c, rank ((charge ps i).get c) ≤ rank (v.get c) := by
  refine ⟨fun p mem => (chargeBill ps).pays (List.mem_map.mpr ⟨p,mem,rfl⟩) i,?_⟩
  intro v valid c
  have low := leastChannel ps i c _ (fun p h => valid p h c)
  simp only [charge]
  split
  · match c with | 0 | 1 => exact low
  · rename_i bad
    have h := leastChannel ps i 1 _ (fun p h => valid p h 1)
    have le := v.ordered 0 1 (by decide)
    have z := zeroRuntime ps i
    have lb : 2 ≤ rank (v.get 1) := by omega
    match c with
    | 0 => exact Nat.le_trans lb le
    | 1 => exact lb

#print axioms leastCharge

/-- A genuine witness for a charge of one rules out zero in every
other payment. This upgrades a rank bound to exact linear use. -/
theorem fairSmall {J : Type} {r : J → Nat} {v : J → Q} {x y : Q}
    (pays : ∀ j, FitsArm (r j) (v j) x) (fair : Fair r v y)
    (le : rank x ≤ rank y) : Usage.Small x y := by
  intro low
  cases x <;> cases y <;> first | rfl | exact absurd le (by decide) | exact absurd low (by decide) | skip
  obtain ⟨j,h⟩ := fair.2 rfl
  have z := pays j (by decide)
  rw [h] at z
  simp [rank] at z

/-- Any total of the arms bounds the charge. With `Pays` alone this fails:
if every arm recurses, a total of one use would pay for no use. -/
theorem chargeLeast {plans : BranchPlans} {k : Uses} (b : Bill (bills plans) k) :
    Within (charge plans) k := by
  exact fun i c => fairSmall (chargeBill plans i c).1 (b i c)
    ((leastCharge plans i).2 (k i) (fun p m => b.pays (List.mem_map.mpr ⟨p,m,rfl⟩) i) c)

theorem storedEvidence {data fs} (ok : storedSafe data fs = .ok ()) {b : Binder}
    (mem : Field.stored b ∈ fs) (paid : b.mode ≠ .index) :
    ∃ a, compute b.ty = .ok a ∧ shareShape data a = true := by
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    cases f with
    | child => exact ih ok (by simpa using mem)
    | stored x =>
      rw [storedSafe] at ok
      split at ok
      · cases h : compute x.ty with
        | error => rw [h] at ok; contradiction
        | ok a =>
          simp only [h,Bind.bind,Except.bind] at ok
          split at ok
          · rcases List.mem_cons.mp mem with e | tail
            · cases e; exact ⟨a,h,by assumption⟩
            · exact ih ok tail
          · contradiction
      · rename_i empty
        rcases List.mem_cons.mp mem with e | tail
        · cases e; simp [paid] at empty
        · exact ih ok tail

theorem reusableStorage {d out key f} (ok : declareData d key f = .ok out)
    {row : Row} (r : row ∈ f.rows) {b : Binder} (mem : Field.stored b ∈ row.fields)
    (paid : b.mode ≠ .index) :
    ∃ a, compute b.ty = .ok a ∧ shareShape d.data a = true :=
  storedEvidence (declaredStorage ok) (List.mem_flatMap.mpr ⟨row,r,mem⟩) paid

#print axioms reusableStorage
end Yuta.Metatheory
