import research.StructuralOrigin.Exact
import research.ResourceOrigin.Equivalence

namespace Yuta.Structural
open Yuta.Term Yuta.Metatheory Yuta.Admission Yuta.Typing
open YutaUsage (Mode)
open Origin (Shape Plans mul)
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

def arms := Origin.spendWith limit

theorem limit_eq (b : Mode) : limit b = Origin.ceiling (Origin.policy b) := by
  cases b with
  | index | copied => rfl
  | pass p => cases p <;> rfl
theorem via_eq (b : Mode) (u : Origin.Row) : via b u = Origin.through b u := by
  funext i; simp only [via,limit_eq,Origin.through]
theorem arms_eq (p : Plans) : arms p = Origin.spend p := by
  rw [arms, funext limit_eq]; rfl
theorem share_eq (b : Mode) : share b ↔ Origin.canRepeat b := by
  rw [show share b ↔ Open b from (copiesPath b).symm]
  rcases b with _|_|(_|_|_|_) <;> simp [Open,Carries,describe,Origin.canRepeat,Origin.policy]
theorem capture_eq (g u) : capture g u ↔ Origin.captures g u := by
  simp only [capture,Origin.captures,share_eq]
theorem budget_eq (g u) : budget g u ↔ Origin.budget g u := by
  simp only [budget,Origin.budget,permit_iff]
theorem reusable_eq (g u) : reusable g u ↔ Origin.reusable g u := by
  simp only [reusable,Origin.reusable,permit_iff,share_eq]

variable {d : Fams} {s : Scope} {l : Bool} {t a : Expr} {v : Origin.Row}

/-- Substitution tests supply the same operations without consulting the
kernel's copying or usage judgments. -/
def rules : Origin.Rules :=
  ⟨fun d g => Hand d (mask g), fun d g => Provide d (mask g),
   fun d g => Supply d (mask g), Carries, permit, via, arms, capture, budget, reusable⟩

abbrev Route := Origin.Rules.Route rules
abbrev Valid := Origin.Rules.Valid rules
abbrev Entry := Origin.Rules.Entry rules
abbrev Module := Origin.Rules.Module rules

theorem rules_eq : rules = Rebuilt.rules := by
  unfold rules Rebuilt.rules
  congr 1
  · funext d g b; exact propext (exactAsk d g b)
  · funext d g m x; exact propext (exactGive d g m x)
  · funext d g ns xs; exact propext (exactFill d g ns xs)
  · exact funext carries
  · funext b x; exact propext (permit_iff b x)
  · funext b u; exact via_eq b u
  · exact funext arms_eq
  · funext g u; exact propext (capture_eq g u)
  · funext g u; exact propext (budget_eq g u)
  · funext g u; exact propext (reusable_eq g u)

theorem route : Route d s l t v ↔ Rebuilt.Route d s l t v := by
  rw [Route,rules_eq]

theorem valid_iff : Valid d s t a ↔ Rebuilt.Valid d s t a := by
  rw [Valid,rules_eq]

theorem term : Valid d s t a ↔ ∃ u, TermOK d s t a u :=
  valid_iff.trans Rebuilt.term

theorem least : Valid d s t a ↔ ∃ u, Closure.Holds (.ok d s t a u) :=
  valid_iff.trans Rebuilt.least

theorem entry {i} : Entry d s i ↔ ItemOK d s i := by
  rw [Entry, rules_eq]
  exact Rebuilt.entry

theorem moduleOK {is} : Module d is ↔ Built d is := by
  rw [Module, rules_eq]
  exact Rebuilt.moduleOK

end Yuta.Structural
