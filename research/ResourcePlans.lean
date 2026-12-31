import Yuta.Kernel.Iota
import Yuta.Kernel.Environment
namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (Q Mode D rank)

-- At grade many only the saturated upper bound matters. At exact grades
-- every alternative must consume the same number, even when it is zero.
def Solves (ps : BranchPlans) (i : Nat) (c : Fin 2) (k : Nat) :=
  ∀ ms b, (ms,b) ∈ ps →
    min 2 (rank ((b.use i).get c) + descentCost ms c * k) ≤ k ∧
    (k ≤ 1 → rank ((b.use i).get c) + descentCost ms c * k = k)

theorem leastChannel (ps : BranchPlans) (i : Nat) (c : Fin 2) (q : Q)
    (ok : Solves ps i c (rank q)) : rank (cost ps i c) ≤ rank q := by
  cases q with
  | none =>
    have all : ps.all (fun (_,b) => (b.use i).get c == 0) = true := by
      apply List.all_eq_true.mpr
      rintro ⟨ms,b⟩ mem
      have h := (ok ms b mem).2 (by decide)
      simp only [rank,Nat.mul_zero,Nat.add_zero] at h
      cases he : (b.use i).get c <;> rw [he] at h <;> first | exact beq_iff_eq.mpr he | contradiction
    simp [cost,all,rank]
  | once =>
    have all : ps.all (fun (ms,b) => rank ((b.use i).get c) + descentCost ms c == 1) = true := by
      apply List.all_eq_true.mpr
      rintro ⟨ms,b⟩ mem
      have h := (ok ms b mem).2 (by decide)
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
      cases he : (b.use i).get 1 <;> rw [he] at le <;> first | exact beq_iff_eq.mpr he | contradiction
    simp [cost,zero]
    rfl
  · split at h <;> contradiction

theorem leastCharge (ps : BranchPlans) (i : Nat) :
    (∀ c, Solves ps i c (rank ((charge ps i).get c))) ∧
    ∀ v : D, (∀ c, Solves ps i c (rank (v.get c))) →
      ∀ c, rank ((charge ps i).get c) ≤ rank (v.get c) := by
  refine ⟨fun c _ _ mem => captureCost mem i c,?_⟩
  intro v valid c
  have low := leastChannel ps i c _ (valid c)
  simp only [charge]
  split
  · match c with | 0 | 1 => exact low
  · rename_i bad
    have h := leastChannel ps i 1 _ (valid 1)
    have le := v.ordered 0 1 (by decide)
    have z := zeroRuntime ps i
    have lb : 2 ≤ rank (v.get 1) := by omega
    match c with
    | 0 => exact Nat.le_trans lb le
    | 1 => exact lb

#print axioms leastCharge
end Yuta.Metatheory

namespace Yuta.Metatheory
open Yuta.Term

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
