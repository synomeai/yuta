import Init

/-! Facts are predicates in a chosen vocabulary. No decidability or
enumerability of realizations is assumed by the polarity below. -/
namespace YutaGen.Relation
variable {I F : Type} (sat : I → F → Prop)

def Models (s : F → Prop) (i : I) := ∀ f, s f → sat i f
def Theory (xs : I → Prop) (f : F) := ∀ i, xs i → sat i f

theorem polarity (xs : I → Prop) (s : F → Prop) :
    (∀ i, xs i → Models sat s i) ↔ (∀ f, s f → Theory sat xs f) :=
  ⟨fun h f hf i hi => h i hi f hf, fun h i hi f hf => h f hf i hi⟩

theorem hull (xs : I → Prop) (i : I) (hi : xs i) :
    Models sat (Theory sat xs) i := fun _ hf => hf i hi

theorem stable (xs : I → Prop) :
    Theory sat (Models sat (Theory sat xs)) = Theory sat xs := by
  funext f
  exact propext ⟨fun h i hi => h i (hull sat xs i hi), fun h i hi => hi f h⟩

-- Replacing a requirement by a description is justified for ALL models
-- exactly when every required fact follows from the description.
theorem replacement (description requirement : F → Prop) :
    (∀ i, Models sat description i → Models sat requirement i) ↔
    (∀ f, requirement f → Theory sat (Models sat description) f) :=
  polarity sat _ _

-- Independent subgoals: an executable refinement rule with a witness.
def combine {A B C : Type} {p : A → Prop} {q : B → Prop} {r : C → Prop}
    (build : A → B → C) (sound : ∀ a b, p a → q b → r (build a b))
    (a : Subtype p) (b : Subtype q) : Subtype r :=
  ⟨build a.val b.val,sound _ _ a.property b.property⟩

-- A diagonal test (the same handler in both branches) can be reused
-- when the selected constraints do not depend on the opposite branch.
theorem diagonal_rule {H : Type} (left right : H → H → Prop)
    (l : ∀ a b, left a b ↔ left a a)
    (r : ∀ a b, right a b ↔ right b b) (a b : H) :
    (left a a ∧ right b b) ↔ (left a b ∧ right a b) :=
  and_congr (l a b).symm (r a b).symm

-- The list operation used by the generator. Exact for separable constraints.
def product {A B : Type} (xs : List A) (ys : List B)
    (p : A → Bool) (q : B → Bool) : List (A × B) :=
  (xs.filter p).flatMap fun a => (ys.filter q).map fun b => (a,b)

theorem product_exact {A B : Type} (xs : List A) (ys : List B)
    (p : A → Bool) (q : B → Bool) (a : A) (b : B) :
    (a,b) ∈ product xs ys p q ↔ a ∈ xs ∧ p a ∧ b ∈ ys ∧ q b := by
  simp [product,List.mem_flatMap,List.mem_map,List.mem_filter,and_assoc,and_left_comm,and_comm]

-- Reuse the rule on executable filters. The certificate concerns the two
-- local predicates; the final dependent proof still goes through YutaCheck.
def certified {A B : Type} (xs : List A) (ys : List B)
    (p : A → Bool) (q : B → Bool) :
    List {z : A × B // p z.1 ∧ q z.2} :=
  (product xs ys p q).attach.map fun z =>
    let h := (product_exact xs ys p q z.val.1 z.val.2).mp z.property
    combine (p := fun a => p a) (q := fun b => q b)
      (r := fun z : A × B => p z.1 ∧ q z.2)
      Prod.mk (fun _ _ hp hq => ⟨hp,hq⟩) ⟨z.val.1,h.2.1⟩ ⟨z.val.2,h.2.2.2⟩

-- Unary marginals lose the equality between bits. Adding the relational
-- observation recovers precisely the original set, without naming either bit.
abbrev Pair := Bool × Bool
def diagonal (x : Pair) := x.1 = x.2
def unary (x f : Pair) := (if f.1 then x.1 else x.2) = f.2
theorem marginal_loss (x : Pair) : Models unary (Theory unary diagonal) x := by
  intro f h
  have ht := h (true,true) rfl
  have hf := h (false,false) rfl
  cases f with
  | mk a b => cases a <;> simp [unary] at ht hf <;> simp_all

theorem relational_exact (x : Pair) :
    Models (fun i (_ : Unit) => diagonal i)
      (Theory (fun i (_ : Unit) => diagonal i) diagonal) x ↔ diagonal x :=
  ⟨fun h => h () (fun _ hi => hi), fun hx _ _ => hx⟩

-- Even universally correct samples need not make the inferred unary
-- description sufficient for a new client demanding equality.
theorem unsafe_transfer :
    Models unary (Theory unary diagonal) (true,false) ∧ ¬ diagonal (true,false) :=
  ⟨marginal_loss _,by simp [diagonal]⟩

end YutaGen.Relation
