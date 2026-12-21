import K97
namespace Yuta.K99

-- Public laws classify candidates. The same choice is shared by all laws.
abbrev Spec (A : Type) := A → Prop
abbrev Verified {A : Type} (S : Spec A) := {a // S a}
variable {A B C : Type}

def entails (S T : Spec A) := ∀ a, S a → T a

-- A construction rule, distinct from logical weakening on a fixed carrier.
structure Rule (S : Spec A) (T : Spec B) where
  build : A → B
  valid : ∀ a, S a → T (build a)

variable {S : Spec A} {T : Spec B} {U : Spec C}
def Rule.apply (r : Rule S T) (x : Verified S) : Verified T :=
  ⟨r.build x.val,r.valid _ x.property⟩

def Rule.thenDo (r : Rule S T) (s : Rule T U) : Rule S U :=
  ⟨s.build ∘ r.build,fun a p => s.valid _ (r.valid a p)⟩

theorem stages (r : Rule S T) (s : Rule T U) (x : Verified S) :
    (r.thenDo s).apply x = s.apply (r.apply x) := rfl

abbrev Relation (X Y : Type) := X → Y → Prop
def satisfies (R : Relation A B) : Spec (A → B) := fun f => ∀ x, R x (f x)

-- For ordinary pure functions. These conversions need no choice axiom.
def pointwise (R : Relation A B) (f : Verified (satisfies R)) :
    (x : A) → {y // R x y} := fun x => ⟨f.val x,f.property x⟩
def collect (R : Relation A B) (p : (x : A) → {y // R x y}) :
    Verified (satisfies R) := ⟨fun x => (p x).val,fun x => (p x).property⟩

theorem pureEquiv (R : Relation A B) :
    (∀ f, collect R (pointwise R f) = f) ∧ (∀ p, pointwise R (collect R p) = p) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

-- Pointwise splitting loses cross-input laws unless they are retained.
theorem noPointwiseUniform :
    ¬ ∃ R : Relation Bool Bool, ∀ f, satisfies R f ↔ f false = f true := by
  rintro ⟨R,h⟩
  have all (x : Bool) := (h (fun _ => x)).mpr rfl
  have e := (h id).mp (fun x => all x x)
  contradiction

-- Observable sufficiency relative to an explicit requirement.
def Gap (S G : Spec A) := ∃ a, S a ∧ ¬ G a
theorem gapBlocks {G : Spec A} (h : Gap S G) : ¬ entails S G := by
  obtain ⟨a,p,q⟩ := h
  exact fun e => q (e a p)
end Yuta.K99
