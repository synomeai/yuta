import Yuta.Kernel.Minimality

/-! A consequence operator can have many fixed points. We want
exactly the statements valid in every closed interpretation. -/
namespace Yuta.Closure
variable {X : Type} (F : (X → Prop) → X → Prop)

def Closed (p : X → Prop) := ∀ {x}, F p x → p x
/-- Facts required by every interpretation closed under the rule. -/
abbrev Least := Yuta.Minimality.required (Closed F) (fun p x => p x)
def Mono := ∀ {p q : X → Prop}, (∀ x, p x → q x) → ∀ x, F p x → F q x

theorem close (m : Mono F) : Closed F (Least F) := by
  intro x h p k
  exact k (m (fun _ a => a p k) _ h)

/-- Monotonicity makes the intersection itself a closed interpretation. -/
theorem minimal (m : Mono F) : Yuta.Minimality.Least (Closed F) id (Least F) :=
  (Yuta.Minimality.least_iff ..).mpr ⟨close F m, fun _ => Iff.rfl⟩

theorem expand (m : Mono F) {x : X} (h : Least F x) : F (Least F) x :=
  h (F (Least F)) fun {_} a => m (fun _ b => close F m b) _ a

theorem fixed (m : Mono F) : F (Least F) = Least F := by
  funext x
  exact propext ⟨fun h => close F m h, expand F m⟩

theorem induction (m : Mono F) (P : X → Prop)
    (h : ∀ x, F (fun y => Least F y ∧ P y) x → P x) :
    ∀ x, Least F x → P x := by
  intro x j
  refine (j (fun y => Least F y ∧ P y) ?_).2
  intro y d
  exact ⟨close F m (m (fun _ z => z.1) y d),h y d⟩

end Yuta.Closure
