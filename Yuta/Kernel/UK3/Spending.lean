import Yuta.Kernel.UK3.Linear
namespace UK3
open UK2
open YutaUsage (Mode Fits Calls)

def Capture (frame : Ctx) (u : Uses) :=
  ∀ i b, frame[i]? = some b → b.mode.weight.get 0 = .many ∨ (u i).get 0 = 0

variable {d : Env} {n : Nat}

def bills (plans : List (List Mode × Info)) : Bills := plans.map fun p => (p.1,p.2.use)

/-- The checker's charge is such a total. -/
theorem chargeBill (plans : List (List Mode × Info)) : Bill (bills plans) (charge plans) := by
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
  induction xs with
  | nil => simp
  | cons z zs ih =>
    unfold capLoop at ok
    rw [List.forIn_cons] at ok
    simp only at ok
    split at ok
    · rename_i h
      simp at h
      exact List.forall_mem_cons.mpr ⟨h,ih ok⟩
    · contradiction

end UK3
