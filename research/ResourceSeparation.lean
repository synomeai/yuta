import research.JointRows
import research.EssentialDependencies
import research.AdmissionPreservation

namespace Yuta.Decision.Requirements
variable {X Y : Type}

def Independent (r : X → Y → Prop) :=
  ∃ (p : X → Prop) (q : Y → Prop), ∀ x y, r x y ↔ p x ∧ q y

theorem independent_iff (r : X → Y → Prop) :
    Independent r ↔ ∀ x x' y y', r x y → r x' y' → r x y' := by
  constructor
  · rintro ⟨p,q,h⟩ x x' y y' a b
    exact (h ..).mpr ⟨((h ..).mp a).1,((h ..).mp b).2⟩
  · intro h
    let joint := fun p : X × Y => r p.1 p.2
    exact ⟨JointRows.possible joint Prod.fst, JointRows.possible joint Prod.snd,
      (JointRows.factor joint).mpr (fun x y => h x.1 y.1 x.2 y.2)⟩

theorem sameRemainders (r : X → Y → Prop) :
    Independent r ↔ ∀ x x', (∃ y, r x y) → (∃ y, r x' y) → r x = r x' := by
  rw [independent_iff]
  constructor
  · rintro h x z ⟨_,a⟩ ⟨_,b⟩
    exact funext fun _ => propext ⟨h _ _ _ _ b,h _ _ _ _ a⟩
  · intro h x z y w a b
    rw [h x z ⟨_,a⟩ ⟨_,b⟩]; exact b

end Yuta.Decision.Requirements

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory YutaUsage Yuta.Decision.Requirements

theorem residualCriterion (m : Mode) :
    Independent (fun x y : D => Fits m (x+y)) ↔
      ∀ x z, (∃ y, Fits m (x+y)) → (∃ y, Fits m (z+y)) →
        remaining m x = remaining m z := by
  rw [sameRemainders]
  simp only [contract_exact,funext_iff,eq_iff_iff]

private theorem separable (m : Mode) (lo : m.low = 0) :
    Independent (fun x y : D => Fits m (x+y)) := by
  refine ⟨Fits m,Fits m,fun x y => ?_⟩
  have high : ∀ i : Fin 2, m.weight.get i ≠ 1 := by
    intro i
    have h := congrArg (fun u : D => u.get 0) lo
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
      cases m with
      | index | copied => decide
      | pass p => cases p <;> first | decide | contradiction
  have z : ∀ a b c : Q, c ≠ 1 → (rank (a+b) ≤ rank c ↔ rank a ≤ rank c ∧ rank b ≤ rank c) := by
    intro a b c; cases a <;> cases b <;> cases c <;> decide
  have bottom : ∀ c : Fin 2, ∀ a : Q, rank (m.low.get c) ≤ rank a := by
    intro c a; rw [lo]; exact Nat.zero_le _
  constructor
  · intro h
    exact ⟨fun i => ⟨bottom i _,((z _ _ _ (high i)).mp (h i).2).1⟩,fun i => ⟨bottom i _,((z _ _ _ (high i)).mp (h i).2).2⟩⟩
  · rintro ⟨a,b⟩ i; exact ⟨bottom i _,(z _ _ _ (high i)).mpr ⟨(a i).2,(b i).2⟩⟩

theorem independentMode (m : Mode) :
    Independent (fun x y : D => Fits m (x+y)) ↔ m.low = 0 := by
  refine ⟨fun h => ?_,separable m⟩
  have pay : Fits m m.low := fun i => ⟨Nat.le_refl _,bounds m i⟩
  have zero : Fits m (0 + 0) := (independent_iff _).mp h 0 m.low m.low 0
    (by rw [Rig.za]; exact pay) (by rw [Rig.ac,Rig.za]; exact pay)
  cases m with
  | index | copied => rfl
  | pass p =>
    cases p <;> first | rfl | exact False.elim ((by decide : ¬ Fits _ (0 + 0)) zero)

#print axioms independentMode
#print axioms residualCriterion
end Yuta.Decision.Total
