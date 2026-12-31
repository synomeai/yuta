import ContextLease

/-! The existing sparse checker calls spentOf in elimW. No Tree needed. -/
namespace Arena.BillMinimal
open UK2 UK3 OneContext Yuta.Memory
open YutaUsage (Q rank Grant D)
variable {ps : Bills} {u : Uses} {i : Nat} {c : Fin 2}

abbrev plans (ps : Bills) := ps.map fun p => (p.1,(⟨.univ 0,p.2⟩ : Info))

theorem zeroIff : cost (plans ps) i c = 0 ↔ ∀ p ∈ ps, (p.2 i).get c = 0 := by
  unfold cost
  have e : ((plans ps).all fun p => (p.2.use i).get c == 0) = true ↔
      ∀ p ∈ ps, (p.2 i).get c = 0 := by simp [plans]
  rw [← e]
  split
  · rename_i yes; exact ⟨fun _ => yes,fun _ => rfl⟩
  · rename_i no
    split <;> simp_all [show (0 : Q) = .none from rfl,show (1 : Q) = .once from rfl]

theorem fairMin (b : Bill ps u) :
    Usage.Small (cost (plans ps) i c) ((u i).get c) := by
  have eq : rank ((u i).get c) ≤ 1 → cost (plans ps) i c = (u i).get c := by
    intro le
    cases k : (u i).get c with
    | none =>
      apply zeroIff.mpr
      intro p h
      have a := b.pays h i c le
      rw [k] at a
      simp [rank] at a
      revert a
      cases (p.2 i).get c <;> decide
    | once =>
      obtain ⟨⟨p,mem⟩,one⟩ := (b i c).2 k
      have nz : ¬ ((plans ps).all fun p => (p.2.use i).get c == 0) = true := by
        simp only [List.all_eq_true,plans,List.forall_mem_map]
        intro all
        have bad : (p.2 i).get c = 0 := eq_of_beq (all p mem)
        change (p.2 i).get c = 1 at one
        rw [one] at bad; cases bad
      unfold cost
      rw [ite_eq_right nz]
      apply ite_eq_left
      apply List.all_eq_true.mpr
      intro q h
      obtain ⟨a,mem,rfl⟩ := List.mem_map.mp h
      have h := b.pays mem i c le
      rw [k] at h
      simpa [rank] using h
    | many => rw [k] at le; contradiction
  refine ⟨?_,eq⟩
  by_cases h : rank ((u i).get c) ≤ 1
  · rw [eq h]; exact Nat.le_refl _
  generalize cost (plans ps) i c = x
  generalize (u i).get c = y at *
  cases x <;> cases y <;> revert h <;> decide

theorem least (b : Bill ps u) : Within (spent ps) u := by
  intro i c
  have l := fairMin (i := i) (c := 0) b
  have r := fairMin (i := i) (c := 1) b
  change Usage.Small ((charge (plans ps) i).get c) ((u i).get c)
  simp only [charge]
  split
  · match c with | 0 => exact l | 1 => exact r
  · rename_i fail
    have ord := (u i).ordered 0 1 (by decide)
    have high : 1 < rank ((u i).get 0) := by
      by_cases h : rank ((u i).get 0) ≤ 1
      · exact (fail (by rw [l.2 h]; exact Nat.le_trans r.1 ord)).elim
      · omega
    have hr : 1 < rank ((u i).get 1) := by
      have low : rank (cost (plans ps) i 0) ≠ 0 := by
        intro z
        have eq : cost (plans ps) i 0 = 0 := by
          revert z; cases cost (plans ps) i 0 <;> decide
        have eq' : cost (plans ps) i 1 = 0 := by
          apply zeroIff.mpr
          intro p h
          have o := (p.2 i).ordered 0 1 (by decide)
          rw [zeroIff.mp eq p h] at o
          revert o; cases (p.2 i).get 1 <;> decide
        exact fail (by rw [eq,eq']; exact Nat.le_refl _)
      have := r.1
      omega
    have hc : 1 < rank ((u i).get c) := by match c with | 0 => exact high | 1 => exact hr
    refine ⟨?_,fun h => by omega⟩
    exact Nat.le_trans (by match c with | 0 | 1 => exact Nat.le_refl 2) hc

/-- A zero runtime charge is equivalent to every branch being zero.
The fallback in charge cannot spoil this implication. -/
theorem support (ps : Bills) (i : Nat) :
    (spent ps i).get 1 = 0 ↔ ∀ p ∈ ps, (p.2 i).get 1 = 0 := by
  rw [← zeroIff]
  change (charge (plans ps) i).get 1 = 0 ↔ _
  simp only [charge]
  split
  · exact Iff.rfl
  · rename_i h
    exact ⟨fun q => (by cases q),fun e => (h (by rw [e]; exact Nat.zero_le _)).elim⟩

theorem sparse (xs : Plans) :
    Bill (denPlans xs) (spentOf xs).den ∧
    (∀ v, Bill (denPlans xs) v → Within (spentOf xs).den v) ∧
    ∀ i, ((spentOf xs).den i).get 1 = 0 ↔ ∀ p ∈ xs, (p.2.den i).get 1 = 0 := by
  rw [denSpent]
  refine ⟨spentBill _,fun _ h => least h,fun j => ?_⟩
  rw [support]; simp only [denPlans,List.forall_mem_map]

theorem refineArms {qs : Bills} (h : Usage.Lighter qs ps) (b : Bill ps u) :
    Within (spent qs) u := least (h.bill b)

theorem perm {qs : Bills} (h : ps.Perm qs) : spent ps = spent qs := by
  have transfer {xs ys : Bills} (perm : xs.Perm ys) : Within (spent xs) (spent ys) := by
    apply least
    intro j k
    have law := spentBill ys j k
    refine ⟨fun a => law.1 ⟨a.val,perm.mem_iff.mp a.property⟩,?_⟩
    intro e
    obtain ⟨a,w⟩ := law.2 e
    exact ⟨⟨a.val,perm.mem_iff.mpr a.property⟩,w⟩
  funext j
  apply YutaUsage.Grade.ext
  intro k
  have eq : ∀ x y : Q, rank x ≤ rank y → rank y ≤ rank x → x = y := by
    intro x y; cases x <;> cases y <;> decide
  exact eq _ _ (transfer h j k).1 (transfer h.symm j k).1

/-- The one local operation needed at *visible* beta redexes.
The caller should retain the original budget for Admit and validation. -/
def beta (arg body : Sparse) : Sparse :=
  (arg.times (body.den 0)).add body.tail

theorem betaDen (arg body : Sparse) :
    (beta arg body).den = Usage.replaceTop arg.den body.den := by
  simp only [beta,Sparse.denAdd,Sparse.denTimes,Sparse.denTail,Usage.replaceTop]

theorem betaWithin (arg body : Sparse) {m : Grant}
    (fit : YutaUsage.Fits m (body.den 0)) :
    Within (beta arg body).den (plus (times m.weight arg.den) (tail body.den)) := by
  rw [betaDen]
  exact Usage.add (Usage.weight fit _) (Usage.self _)

theorem betaSupport (arg body : Sparse) (i : Nat) :
    ((beta arg body).den i).get 1 ≠ 0 ↔
      (body.den 0).get 1 ≠ 0 ∧ (arg.den i).get 1 ≠ 0 ∨ (body.den (i+1)).get 1 ≠ 0 := by
  have h : ∀ x y z : Q, x * y + z ≠ 0 ↔ x ≠ 0 ∧ y ≠ 0 ∨ z ≠ 0 := by
    intro x y z; cases x <;> cases y <;> cases z <;> decide
  rw [betaDen]
  exact h _ _ _

#print axioms least
#print axioms sparse
#print axioms perm
#print axioms betaWithin
#print axioms betaSupport
end Arena.BillMinimal
