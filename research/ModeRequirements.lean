import research.Four.Limits
namespace Yuta.Foundation.Modes
open YutaUsage
open Yuta.Four (frame1)

inductive Ask where
  | budget (amount : D)
  | marked

def ask (m : Grant) : Ask → Bool
  | .budget d => decide (Fits m d)
  | .marked => Yuta.Admission.marks (frame1 m) 0

/-- Five unmarked modes cannot be distinguished by two bits. -/
theorem lowerTwo (f : Grant → Bool × Bool) :
    ∃ x y, ask x .marked = false ∧ ask y .marked = false ∧ f x = f y ∧ x ≠ y := by
  let xs : List Grant := [.index,.linear,.erased,.reuse,.ghostReuse]
  let bits := [(true,true),(true,false),(false,true),(false,false)]
  have unmarked : ∀ x ∈ xs, ask x .marked = false := by
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl) <;> decide
  apply Classical.byContradiction
  intro no
  have distinct : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (show xs.Nodup by decide).imp_of_mem fun hx hy ne eq =>
      no ⟨_,_,unmarked _ hx,unmarked _ hy,eq,ne⟩
  have bound := distinct.length_le_of_subset (l₂ := bits) (by
    rintro ⟨_|_,_|_⟩ _ <;> decide)
  simp [xs,bits] at bound

/-- A fixed triple must include the marker, leaving just two bits
for all unmarked modes. -/
theorem lowerThree (a b c : Ask) :
    ¬ Function.Injective (fun m => (ask m a, ask m b, ask m c)) := by
  intro inj
  have marker : a = .marked ∨ b = .marked ∨ c = .marked := by
    have same (q : Ask) (h : q ≠ .marked) : ask .index q = ask .copied q := by
      cases q with
      | marked => contradiction
      | budget u => exact decide_eq_decide.mpr (Yuta.Four.budgetAlone.1 u)
    apply Classical.byContradiction
    intro no
    have e := inj (Prod.ext (same a (fun h => no (.inl h))) (Prod.ext
      (same b (fun h => no (.inr (.inl h)))) (same c (fun h => no (.inr (.inr h))))))
    cases e
  rcases marker with rfl|rfl|rfl
  · obtain ⟨x,y,l,r,h,n⟩ := lowerTwo fun m => (ask m b,ask m c)
    exact n (inj (Prod.ext (l.trans r.symm) h))
  · obtain ⟨x,y,l,r,h,n⟩ := lowerTwo fun m => (ask m a,ask m c)
    exact n (inj (Prod.ext (Prod.mk.inj h).1 (Prod.ext (l.trans r.symm) (Prod.mk.inj h).2)))
  · obtain ⟨x,y,l,r,h,n⟩ := lowerTwo fun m => (ask m a,ask m b)
    exact n (inj (Prod.ext (Prod.mk.inj h).1 (Prod.ext (Prod.mk.inj h).2 (l.trans r.symm))))

/-- The last question is chosen from the first two answers. -/
def adaptive (m : Grant) :=
  let free := ask m (.budget 0)
  let ghost := ask m (.budget (Grant.erased).weight)
  (free,ghost,ask m (if free && !ghost then .marked else if free then .budget 1 else .budget Grant.mixed.weight))

theorem upperThree : Function.Injective adaptive := by
  intro x y
  rcases x.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases y.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end Yuta.Foundation.Modes
