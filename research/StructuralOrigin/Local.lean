import research.StructuralOrigin.General
import research.StructuralOrigin.Classification

namespace Yuta.Structural
open Rigidity Origin YutaUsage

/-- A client of one live position. Both projections have a source,
so their assignment maps exist automatically. -/
def Live (F : Forward) (w : Paths) := F.R 1 w.length ∧ F.R 1 (w.count true)

/-- Change just one edge of a non-singleton client to hidden.
No logical position is deleted, and singleton clients are untouched. -/
def Hide (F : Forward) :=
  ∀ w : Paths, w ≠ [] → Live F (true :: w) → Live F (false :: w)

/-- Classification at one position suffices for both path and map clients. -/
private theorem Hide.classify {F : Forward} (h : Hide F) :
    (∀ n, F.R 1 n) ∨ (∀ n, F.R 1 n ↔ n = 1) := by
  apply F.criterion.mpr
  intro n l ok
  have down (i : Nat) (le : i ≤ n) (e : F.R 1 i) : F.R 1 0 := by
    induction i with
    | zero => exact e
    | succ i ih =>
      let w := List.replicate i true ++ List.replicate (n-(i+1)) false
      have len : w.length + 1 = n := by simp [w]; omega
      have ne : w ≠ [] := by intro z; rw [z,List.length_nil] at len; omega
      have count : w.count true = i := by simp [w,List.count_eq_zero]
      have live : Live F (true :: w) := by
        simpa [Live,len,count,ok] using e
      apply ih (by omega)
      simpa [count] using (h w ne live).2
  exact down n (Nat.le_refl _) ok

theorem minimal (F : Forward) :
    Hide F ↔ (∀ w, Live F w ↔ Accept (.linear) w) ∨
             (∀ w, Live F w ↔ Accept (.reuse) w) := by
  have many (w) : Accept (.reuse) w := (path _ _).mpr (by simp [show policy .reuse = .free true from rfl,allows])
  constructor
  · intro h
    rcases h.classify with free|one
    · right; intro w; exact iff_of_true ⟨free _,free _⟩ (many w)
    · left; intro w
      simp only [Live,one,privateLive]
      cases w with
      | nil => simp
      | cons x xs => cases x <;> cases xs <;> simp
  · rintro (one|free) w ne e
    · have eq := (privateLive _).mp ((one _).mp e)
      exact False.elim (ne (List.cons.inj eq).2)
    · exact (free _).mpr (many _)

/-- Even just the two smallest duplication/discard probes cannot
detect all violations of Hide. -/
theorem odd :
    ¬ Live (Forward.cycle 2) [] ∧ ¬ Live (Forward.cycle 2) [true,true] ∧
    Live (Forward.cycle 2) [true,true,true] ∧ ¬ Hide (Forward.cycle 2) := by
  refine ⟨by simp [Live,Forward.cycle],by simp [Live,Forward.cycle],by simp [Live,Forward.cycle],fun h => ?_⟩
  exact (show ¬ Live (Forward.cycle 2) [false,true,true] by simp [Live,Forward.cycle])
    (h [true,true] (by simp) (by simp [Live,Forward.cycle]))


/-- The weaker law suffices at every actual source arity, even if the
two observers disagree at larger sources. -/
def assign (F : Forward) (x y : Nat) :=
  Nonempty (Fin y → Fin x) ∧ F.R x y

theorem represent (F : Forward) :
    Hide F ↔ ∃ T : Test, ∀ x, x ≤ 1 → ∀ y, assign F x y ↔ Maps T x y := by
  constructor
  · intro h
    obtain ⟨T,t⟩ : ∃ T : Test, ∀ y, F.R 1 y ↔ T.same 1 y := by
      rcases h.classify with free|one
      · exact ⟨blind,fun y => iff_of_true (free y) trivial⟩
      · exact ⟨discrete,fun y => (one y).trans eq_comm⟩
    refine ⟨T,fun x l y => ?_⟩
    rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl
    · unfold assign Maps
      apply and_congr_right
      rintro ⟨f⟩
      cases y with
      | zero => exact iff_of_true (F.eqv.refl _) (T.eqv.refl _)
      | succ n => exact Fin.elim0 (f 0)
    · simp only [assign,Maps,t]
  · rintro ⟨T,h⟩
    have one (y) : F.R 1 y ↔ T.same 1 y := by
      have z := h 1 (by decide) y
      have f : Nonempty (Fin y → Fin 1) := ⟨fun _ => 0⟩
      simpa only [assign,Maps,f,true_and] using z
    intro w ne e
    have len : 1 ≠ (true :: w).length := by simp [ne]
    have eq := collision T ((one _).mp e.1) len
    exact ⟨(one _).mpr (trivialize T eq _ _),(one _).mpr (trivialize T eq _ _)⟩

end Yuta.Structural
