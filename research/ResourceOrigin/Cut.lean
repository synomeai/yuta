import research.ResourceOrigin.Choices
import research.Closure.Cut

namespace Yuta.Origin
open Closure Yuta.Term Yuta.Metatheory YutaUsage

/-- UK-H67 fixes the linear action. Covering all permitted paths and
being permitted fixes the scalar after projection. -/
theorem forcedCut (p : Port) (v : Uses) (F : D → Uses → Uses) (h : Cut.Extends v F)
    (a : D) (legal : permits p (forget a))
    (covers : ∀ s, permits p s → Below s (forget a)) (u : Uses) (i : Nat) :
    proj (F a u) i = add (mul (ceiling p) (proj v i)) (proj u i) := by
  rw [Cut.forced h]
  simp only [Cut.chargeArg,proj,plus,times,merge,scale,(maximum p _).mp ⟨legal,covers⟩]

/-- A substitution coefficient obtained without reading Mode.weight. -/
theorem cut (p : Port) (x y : Paths) (b : Mode) (h : policy b = p) :
    forget (b.weight * measure x + measure y) =
      shape (plug (rep (ceiling p)) x ++ y) := by
  rw [merge,scale,(coeff b).1,h,projects,projects,append,subst,onto]

/-- Looking only at the projected path contract cannot choose between
one surviving path with hidden uses and multiple surviving paths. -/
theorem nonUnique :
    mixed ≠ top ∧ forget mixed = forget top ∧
    (∀ p, permits p (forget mixed) ↔ permits p (forget top)) ∧
    (∀ s, permits (.free true) s → Below s (forget mixed)) := by
  refine ⟨?_,rfl,fun _ => Iff.rfl,((maximum (.free true) _).mpr rfl).2⟩
  intro e
  have h := congrArg (fun d : D => d.get 1) e
  cases h

end Yuta.Origin
