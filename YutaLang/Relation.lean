import Std

/-! A row is a joint witness, including evidence. Keep the row until all
restrictions have been applied. No assumptions on how rows were found. -/
namespace YutaLang.Relation
variable {α β : Type}

def restrict (rows : List α) (tests : List (α → Bool)) :=
  rows.filter fun row => tests.all (· row)

theorem supported (rows : List α) (tests : List (α → Bool)) (r : α) :
    r ∈ restrict rows tests ↔ r ∈ rows ∧ ∀ t ∈ tests, t r = true := by
  simp [restrict]

theorem resume (rows : List α) (a b : List (α → Bool)) :
    restrict (restrict rows a) b = restrict rows (a ++ b) := by
  simp [restrict, List.filter_filter, Bool.and_comm]

theorem order (rows : List α) {a b : List (α → Bool)} (h : a.Perm b) :
    restrict rows a = restrict rows b := by
  have e : (fun x => a.all (· x)) = (fun x => b.all (· x)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, h.mem_iff]
  exact congrArg (fun p => rows.filter p) e

theorem project (rows : List α) (tests : List (α → Bool)) (view : α → β) (v : β) :
    v ∈ (restrict rows tests).map view ↔
      ∃ r ∈ rows, (∀ t ∈ tests, t r = true) ∧ view r = v := by
  simp [List.mem_map, supported, and_assoc]

-- Factoring independent arms is exact only when no test couples their rows.
theorem independent (xs : List α) (ys : List β)
    (a : List (α → Bool)) (b : List (β → Bool)) (x : α) (y : β) :
    x ∈ restrict xs a ∧ y ∈ restrict ys b ↔
      (x ∈ xs ∧ y ∈ ys) ∧ (∀ t ∈ a, t x = true) ∧ (∀ t ∈ b, t y = true) := by
  simp only [supported]
  exact ⟨fun ⟨⟨i,j⟩,k,l⟩ => ⟨⟨i,k⟩,j,l⟩, fun ⟨⟨i,k⟩,j,l⟩ => ⟨⟨i,j⟩,k,l⟩⟩

end YutaLang.Relation

-- Semantics independent of enumeration. α can be a dependent package
-- containing terms, the evidence for those terms and a resource plan.
namespace YutaLang.Relation
variable {α β γ : Type}

def residual (valid fixed : α → Prop) : α → Prop := fun x => valid x ∧ fixed x

def possible (valid : α → Prop) (view : α → β) : β → Prop :=
  fun v => ∃ x, valid x ∧ view x = v

theorem specialize (valid p q : α → Prop) (x : α) :
    residual (residual valid p) q x ↔ residual valid (fun t => p t ∧ q t) x :=
  and_assoc

-- A finite table can be used if it represents the original relation.
theorem representation (valid : α → Prop) (rows : List α)
    (exactRows : ∀ x, x ∈ rows ↔ valid x) (tests : List (α → Bool))
    (view : α → β) (v : β) :
    v ∈ (restrict rows tests).map view ↔
      possible (residual valid (fun x => ∀ t ∈ tests, t x = true)) view v := by
  rw [project]
  simp only [possible, residual, exactRows, and_assoc]

-- The product of marginals recovers the joint relation exactly when
-- independently chosen coordinates can always be recombined.
theorem factor (r : β × γ → Prop) :
    (∀ b c, r (b,c) ↔ possible r Prod.fst b ∧ possible r Prod.snd c) ↔
    (∀ x y, r x → r y → r (x.1,y.2)) := by
  constructor
  · intro h x y hx hy
    exact (h _ _).2 ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩
  · intro h b c
    constructor
    · intro hr
      exact ⟨⟨(b,c),hr,rfl⟩,⟨(b,c),hr,rfl⟩⟩
    · rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩
      exact h x y hx hy

end YutaLang.Relation
