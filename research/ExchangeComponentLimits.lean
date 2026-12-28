import research.ExchangeComponent
import research.CheckerRuleConservation
namespace M1.Wiring.Limits
open UK2 UK3
theorem sig : Signature {} := signature (by decide)
def out : Ctx := [⟨lin,.univ 1⟩]

-- Two real, safe implementations for one type request.
def provide (t : Expr) (ty : Judges {} [] t (.univ 1)) (u : Spends {} [] t zero) :
    Wire {} out [] where
  sub := fun _ => t
  cost := fun _ => zero
  safe := by intro _ _ i; exact Fin.elim0 i
  valid := by
    refine ⟨?_,⟨⟨rfl,?_,?_,?_⟩,?_,?_⟩,?_⟩
    · intro i b e
      cases i with
      | zero => simp [out] at e; subst b; simpa [lift,mapVars] using ty
      | succ => simp [out] at e
    · intro x y; funext i; rfl
    · intro x y; funext i
      change (0 : YutaUsage.D) = x * 0
      rw [YutaUsage.Rig.mc, YutaUsage.Rig.zm]
    · exact fun {_ _ _ _} _ _ _ => .zero
    · intro e i h; contradiction
    · intro _ _ i b h; simp [resources] at h
    · exact fun _ _ _ => u

def a := provide (.univ 0) .univ .univ
def b := provide (.pi .many .index (.univ 0) (.univ 0)) (.pi .univ .univ) .pi

-- A dispatcher that overrides its input only when no imports remain.
def dispatch : Service {} out out := fun k x =>
  match k with
  | [] => a
  | _::_ => x

theorem impossible : ¬ ∃ w, Models sig dispatch w := by
  rintro ⟨w,m⟩
  have q : w = unit {} out := unique sig _ w m
  subst w
  have e := m [] b
  rw [leftId] at e
  have bad : Expr.univ 0 = Expr.pi .many .index (.univ 0) (.univ 0) :=
    congrArg (fun z : Wire {} out [] => z.sub 0) e
  contradiction

-- The identity alone cannot distinguish these services.
theorem sameProbe : extract dispatch = extract (fun _ x => x : Service {} out out) := rfl

-- Raw wire equality observes even out-of-scope indices.
def junk : Wire {} [] [] where
  sub := fun _ => .univ 0
  cost := id
  valid := ⟨by intro i b h; simp at h,(unit {} []).valid.2.1,by intro i b h; simp at h⟩
  safe := fun _ h => h

theorem tooFine : junk ≠ unit {} [] ∧
    ∀ t, fixedAt 0 t = true → run junk.sub t = run (unit {} []).sub t := by
  constructor
  · intro h
    have bad : Expr.univ 0 = Expr.var 0 := congrArg (fun z : Wire {} [] [] => z.sub 0) h
    contradiction
  · intro t h
    exact (fixedRun h junk.sub).trans (fixedRun h (unit {} []).sub).symm

#print axioms impossible
#print axioms tooFine
end M1.Wiring.Limits
