/-! Forward images and universal preconditions for arbitrary relations.
An empty set of outcomes satisfies every universal precondition. -/
namespace Yuta.Relational
variable {A B C : Type}

abbrev Rel (A B : Type) := A → B → Prop
def seq (r : Rel A B) (s : Rel B C) : Rel A C :=
  fun a c => ∃ b, r a b ∧ s b c
def image (r : Rel A B) (P : A → Prop) (b : B) := ∃ a, P a ∧ r a b
def box (r : Rel A B) (Q : B → Prop) (a : A) := ∀ b, r a b → Q b
def entails (P Q : A → Prop) := ∀ x, P x → Q x

/-- A predicate is determined by all its sufficient conditions. -/
theorem entails_ext (Q W : A → Prop) :
    (∀ P, entails P Q ↔ entails P W) ↔ W = Q := by
  constructor
  · intro e
    funext h
    exact propext ⟨(e W).mpr (fun _ x => x) h,(e Q).mp (fun _ x => x) h⟩
  · rintro rfl _
    rfl

theorem adjunction (r : Rel A B) (P : A → Prop) (Q : B → Prop) :
    entails (image r P) Q ↔ entails P (box r Q) :=
  ⟨fun h a g b e => h b ⟨a,g,e⟩,fun h b ⟨a,g,e⟩ => h a g b e⟩

theorem box_seq (r : Rel A B) (s : Rel B C) (q : C → Prop) :
    box (seq r s) q = box r (box s q) := by
  funext x
  exact propext ⟨fun h y a z b => h z ⟨y,a,b⟩,fun h z ⟨y,a,b⟩ => h y a z b⟩
end Yuta.Relational
