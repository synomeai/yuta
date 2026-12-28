import research.ResourcesSubstitutionSupport
import research.ResourcesPathArms

namespace Yuta.Structural
open YutaUsage UK2 UK3
open Origin (Shape Plans logical runtime mul)
open Origin.Shape

def limit (b : Mode) : Shape :=
  let s := describe b
  let w := s.supply.toList
  Origin.shape (if s.meter then w else w ++ w)
def via (b : Mode) (u : Origin.Row) : Origin.Row := fun i => mul (limit b) (u i)

def share (m : Mode) := ∃ x, Accept m [x,x]
def capture (g : Ctx) (u : Origin.Row) :=
  ∀ i b, g[i]? = some b → share b.mode ∨ u i = empty
def budget (g : Ctx) (u : Origin.Row) :=
  ∀ i b, g[i]? = some b → permit b.mode (u i)
def reusable (g : Ctx) (u : Origin.Row) :=
  ∀ i b, g[i]? = some b → u i ≠ empty → share b.mode ∧ permit b.mode (u i)

def keep (read : Shape → Nat) (bs : List Mode) (s : Shape) :=
  read s + (bs.map fun b => read (limit b)).sum == 1

def arms (ps : Plans) : Origin.Row := fun i =>
  if ps.all (fun p => logical (p.2 i) == 0) then empty
  else if ps.all (fun p => runtime (p.2 i) == 0) then
    if ps.all (fun p => keep logical p.1 (p.2 i)) then hidden else hiddenMany
  else if ps.all (fun p => keep logical p.1 (p.2 i) && keep runtime p.1 (p.2 i))
    then visible else other

theorem limit_eq (b : Mode) : limit b = Origin.ceiling (Origin.policy b) := by
  cases b with
  | index | copied => rfl
  | pass p => cases p <;> rfl
theorem via_eq (b : Mode) (u : Origin.Row) : via b u = Origin.through b u := by
  funext i; simp only [via,limit_eq,Origin.through]
theorem arms_eq (p : Plans) : arms p = Origin.spend p := by
  funext i; simp only [arms,keep,limit_eq,Origin.spend,Origin.keepOne]; rfl
theorem share_eq (b : Mode) : share b ↔ Origin.canRepeat b := by
  rw [show share b ↔ Open b from (copiesPath b).symm]
  rcases b with _|_|(_|_|_|_) <;> simp [Open,Carries,describe,Origin.canRepeat,Origin.policy]
theorem capture_eq (g u) : capture g u ↔ Origin.captures g u := by
  simp only [capture,Origin.captures,share_eq]
theorem budget_eq (g u) : budget g u ↔ Origin.budget g u := by
  simp only [budget,Origin.budget,permit_iff]
theorem reusable_eq (g u) : reusable g u ↔ Origin.reusable g u := by
  simp only [reusable,Origin.reusable,permit_iff,share_eq]

end Yuta.Structural
