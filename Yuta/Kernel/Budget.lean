import Yuta.Kernel.Typing

/-!
# Linear budgets

The specification uses `Yuta.Typing.Budget` (lookup by name). Enumeration uses
`Yuta.Metatheory.InBudget` (bounded positions). `Within` preserves both limits in each
channel. `Usage.Upper` forgets the lower limit and the execution channel.
-/
namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (D Q Mode Fits rank)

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
open YutaUsage (D Q Mode Fits rank)

abbrev Usage.Small (x y : Q) := rank x ≤ rank y ∧ (rank y ≤ 1 → x = y)

/-- Demand can shrink only where the original grade was unbounded. -/
def Within (v u : Uses) := ∀ i c, Usage.Small ((v i).get c) ((u i).get c)

namespace Usage
variable {g : Ctx} {u v w : Uses}

theorem self (u : Uses) : Within u u := fun _ _ => ⟨Nat.le_refl _,fun _ => rfl⟩
theorem trans (a : Within u v) (b : Within v w) : Within u w := by
  intro i c
  exact ⟨Nat.le_trans (a i c).1 (b i c).1,fun h => ((a i c).2 (Nat.le_trans (b i c).1 h)).trans ((b i c).2 h)⟩

theorem fits {m : Mode} (a : Within u v) (i) (k : Fits m (v i)) : Fits m (u i) := by
  intro c
  have hp : ∀ x y : Q, Small x y → rank (m.low.get c) ≤ rank y →
      rank y ≤ rank (m.weight.get c) → rank (m.low.get c) ≤ rank x := by
    intro x y
    match c with
    | 0 | 1 => cases m with
      | index | copied => cases x <;> cases y <;> decide
      | pass l => cases l <;> cases x <;> cases y <;> decide
  exact ⟨hp _ _ (a i c) (k c).1 (k c).2,Nat.le_trans (a i c).1 (k c).2⟩

-- Only the logical upper bound is needed to rule out capture.
def Upper (frame : Ctx) (u : Uses) := ∀ i b, frame[i]? = some b →
  rank ((u i).get 0) ≤ rank (b.mode.weight.get 0)
theorem _root_.Yuta.Typing.Budget.upper (a : Yuta.Typing.Budget g u) : Upper g u :=
  fun i b e => (a i b e 0).2

theorem upperBudget (a : InBudget g u) : Upper g u :=
  (Yuta.Typing.Budget.iff_fin.mpr a).upper

theorem Upper.lower (h : Upper g v) (e : Within u v) : Upper g u :=
  fun i b f => Nat.le_trans (e i 0).1 (h i b f)

end Usage

/-- The pointwise preservation of Fits lifts to every binding. -/
theorem _root_.Yuta.Typing.Budget.within {u v frame} (ok : Yuta.Typing.Budget frame u) (h : Within v u) :
    Yuta.Typing.Budget frame v :=
  fun i b e => Usage.fits h i (ok i b e)

theorem Within.budget {u v frame} (h : Within v u) (ok : InBudget frame u) :
    InBudget frame v :=
  Yuta.Typing.Budget.iff_fin.mp ((Yuta.Typing.Budget.iff_fin.mpr ok).within h)

end Yuta.Metatheory
