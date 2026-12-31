import research.ComponentWiring
import research.ResourceConservation
namespace Yuta.Decision.Sharing
open Yuta.Term Yuta.Metatheory YutaUsage

theorem linearOne (a : D) : Fits lin a ↔ a = 1 := by
  constructor
  · exact fun h => h.exact rfl
  · rintro rfl; decide

theorem simultaneous (a b : D) :
    Fits lin (a+b) ↔ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  rw [linearOne]
  constructor
  · intro h
    have ch (i : Fin 2) : (a.get i = 1 ∧ b.get i = 0) ∨ (a.get i = 0 ∧ b.get i = 1) := by
      have e : a.get i + b.get i = (1 : Q) := congrArg (fun x : D => x.get i) h
      revert e
      generalize a.get i = x
      generalize b.get i = y
      cases x <;> cases y <;> decide
    have ha := a.ordered 0 1 (by decide)
    have hb := b.ordered 0 1 (by decide)
    rcases ch 0 with ⟨p,q⟩|⟨p,q⟩ <;> rcases ch 1 with ⟨u,v⟩|⟨u,v⟩
    · left; constructor <;> apply Grade.ext <;> intro i <;> match i with
      | 0 => assumption
      | 1 => assumption
    · rw [q,v] at hb; contradiction
    · rw [p,u] at ha; contradiction
    · right; constructor <;> apply Grade.ext <;> intro i <;> match i with
      | 0 => assumption
      | 1 => assumption
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rfl

theorem independent (g : Ctx) (u v : Uses)
    (only : ∀ i : Fin g.length, (g.get i).mode = lin) :
    InBudget g (plus u v) ↔ ∀ i : Fin g.length,
      (u i = 1 ∧ v i = 0) ∨ (u i = 0 ∧ v i = 1) := by
  simp only [InBudget,only,plus,simultaneous]

-- Two non-recursive alternatives, with exact unit budget on both channels.
def alternatives (a b : D) : BranchPlans := [([],⟨.univ 0,fun _ => a⟩),([],⟨.univ 0,fun _ => b⟩)]

theorem channel (x y : Q) :
    (if (x == 0 && y == 0) then (0 : Q)
     else if (rank x == 1 && rank y == 1) then 1 else .many) = 1 ↔ x = 1 ∧ y = 1 := by
  cases x <;> cases y <;> decide

theorem branch (a b : D) :
    Fits lin (charge (alternatives a b) 0) ↔ a = 1 ∧ b = 1 := by
  have rule (c : Fin 2) : cost (alternatives a b) 0 c = 1 ↔ a.get c = 1 ∧ b.get c = 1 := by
    simpa [cost,alternatives,descentCost] using channel (a.get c) (b.get c)
  rw [linearOne]
  constructor
  · intro e
    simp only [charge] at e
    split at e
    · have l := (rule 0).mp (congrArg (fun x : D => x.get 0) e)
      have r := (rule 1).mp (congrArg (fun x : D => x.get 1) e)
      exact ⟨Grade.ext (fun | 0 => l.1 | 1 => r.1), Grade.ext (fun | 0 => l.2 | 1 => r.2)⟩
    · have bad := congrArg (fun x : D => x.get 0) e; contradiction
  · rintro ⟨rfl,rfl⟩; apply Grade.ext; intro i; match i with
    | 0 => rfl
    | 1 => rfl

theorem reuse (a b : D) : Fits (.pass .reuse) (a+b) := by
  intro i
  generalize (a+b).get i = x
  match i with
  | 0 | 1 => cases x <;> decide

theorem afterWire {d g h} (w : Wiring.Wire d g h) (u v : Uses)
    (ok : InBudget (resources d g) (plus u v)) :
    InBudget (resources d h) (plus (w.cost u) (w.cost v)) := by
  rw [← w.valid.2.1.linear.add]
  exact w.safe _ ok

#print axioms branch
#print axioms independent
#print axioms afterWire
end Yuta.Decision.Sharing
