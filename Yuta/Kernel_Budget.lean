import Yuta.Kernel_Typing

/-!
# Linear budgets

The specification uses `Yuta.Typing.Budget` (lookup by name). Enumeration uses
`Yuta.Metatheory.InBudget` (bounded positions). `Within` preserves both limits in each
channel. `Usage.Upper` forgets the lower limit and the execution channel.
-/
namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (D Q Grant Fits rank)

/-- Finite-index view of `Yuta.Typing.Budget` for enumeration and matrix proofs. -/
abbrev InBudget (g : Ctx) (u : Uses) :=
  ∀ i : Fin g.length, Fits (g.get i).mode (u i.val)

end Yuta.Metatheory

namespace Yuta.Typing.Budget
open Yuta.Term Yuta.Metatheory

/-- A lookup proof and a bounded index select exactly the same bindings.
This is the only change of indices needed by the executable decision. -/
theorem iff_fin {g : Ctx} {u : Uses} : Budget g u ↔ InBudget g u := by
  constructor
  · exact fun h i => h i _ (List.getElem?_eq_getElem i.isLt)
  · intro h i b e
    obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp e
    exact h ⟨i,l⟩

end Yuta.Typing.Budget

namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (D Q Grant Fits rank)

abbrev Usage.Small (x y : Q) := rank y ≤ 1 → x = y

/-- Demand can shrink only where the original grade was unbounded. -/
def Within (v u : Uses) := ∀ i c, Usage.Small ((v i).get c) ((u i).get c)

namespace Usage
variable {g : Ctx} {u v w : Uses}

theorem Small.le {x y : Q} (h : Small x y) : rank x ≤ rank y := by
  by_cases low : rank y ≤ 1
  · exact Nat.le_of_eq (congrArg rank (h low))
  · exact Nat.le_trans (YutaUsage.rank_le x) (Nat.lt_of_not_ge low)

theorem Small.trans {x y z : Q} (a : Small x y) (b : Small y z) : Small x z :=
  fun h => (a (Nat.le_trans b.le h)).trans (b h)

theorem small_iff (x y : Q) : Small x y ↔ x = y ∨ y = .many := by
  cases x <;> cases y <;> decide

/-- The same grade inclusion governs call counts and ordinary budgets. -/
theorem calls_iff (k : YutaUsage.Calls) (n : Nat) :
    Small (YutaUsage.clip n) k.val ↔ n = 1 ∨ k = .many := by
  rw [small_iff]
  rcases k.eq_once_or_many with rfl | rfl
  · simp [YutaUsage.Calls.once,YutaUsage.Calls.many,YutaUsage.clip_one]
  · exact iff_of_true (.inr rfl) (.inr rfl)

/-- Every finite channel is exact. Only a repeated channel permits weakening. -/
theorem fits_iff {m : Grant} {x : D} : Fits m x ↔ ∀ c, Small (x.get c) (m.weight.get c) := by
  rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    have le := x.ordered 0 1 (by decide)
    simp only [Fits,Fin.forall_fin_two,small_iff]
    revert le
    generalize x.get 0 = a
    generalize x.get 1 = b
    cases a <;> cases b <;> decide

/-- Runtime demand is exact at zero and one, independently of the logical allowance. -/
theorem _root_.YutaUsage.Fits.runtimeExact {m : Grant} {d : D} {q : Q} (ok : Fits m d)
    (e : m.runtime = q) (finite : q ≠ .many := by decide) : d.get 1 = q := by
  have h := (small_iff ..).mp (fits_iff.mp ok 1)
  rw [Grant.runtime_eq,e] at h
  exact h.resolve_right finite

theorem self (u : Uses) : Within u u := fun _ _ _ => rfl
theorem trans (a : Within u v) (b : Within v w) : Within u w :=
  fun i c => Small.trans (a i c) (b i c)

theorem smaller {x y a b} (h : Small x y) (k : Small a b) : Small (x+a) (y+b) := by
  revert h k; cases x <;> cases y <;> cases a <;> cases b <;> decide +revert

theorem add {z : Uses} (a : Within u v) (b : Within w z) : Within (plus u w) (plus v z) :=
  fun i c => smaller (a i c) (b i c)

theorem fits {m : Grant} (a : Within u v) (i) (k : Fits m (v i)) : Fits m (u i) :=
  fits_iff.mpr fun c => Small.trans (a i c) (fits_iff.mp k c)

-- Only the logical upper bound is needed to rule out capture.
def Upper (frame : Ctx) (u : Uses) := ∀ i b, frame[i]? = some b →
  rank ((u i).get 0) ≤ rank (b.mode.weight.get 0)
theorem _root_.Yuta.Typing.Budget.upper (a : Yuta.Typing.Budget g u) : Upper g u :=
  fun i b e => (a i b e 0).2

theorem upperBudget (a : InBudget g u) : Upper g u :=
  (Yuta.Typing.Budget.iff_fin.mpr a).upper

theorem Upper.lower (h : Upper g v) (e : Within u v) : Upper g u :=
  fun i b f => Nat.le_trans (e i 0).le (h i b f)

end Usage

/-- The pointwise preservation of Fits lifts to every binding. -/
theorem _root_.Yuta.Typing.Budget.within {u v frame} (ok : Yuta.Typing.Budget frame u) (h : Within v u) :
    Yuta.Typing.Budget frame v :=
  fun i b e => Usage.fits h i (ok i b e)

theorem Within.budget {u v frame} (h : Within v u) (ok : InBudget frame u) :
    InBudget frame v :=
  Yuta.Typing.Budget.iff_fin.mp ((Yuta.Typing.Budget.iff_fin.mpr ok).within h)

end Yuta.Metatheory

namespace Yuta.Typing
open Yuta.Metatheory
open YutaUsage (D Grant Fits)

theorem noPaid {x : D} (h : x.get 0 = 0) : x = 0 := by
  apply YutaUsage.Grade.ext
  intro c
  have le := x.ordered 0 c (Nat.zero_le _)
  rw [h] at le
  exact YutaUsage.rank_injective (Nat.le_antisymm le (Nat.zero_le _))

end Yuta.Typing
