import YutaLang.Relation

/-! B4.2a. C includes everything observable at acceptance. A completion
can itself be a dependent package. none denotes an illegal assembly. -/
namespace OpenCorrectness
variable {A B C : Type}

def accepts (S : C → Prop) (x : A → Option C) (a : A) : Prop :=
  ∃ c, x a = some c ∧ S c

-- The partial assignment can change the space of remaining choices.
theorem stages (S : C → Prop) (x : A → Option C) (u : B → Option A) (b : B) :
    accepts S (fun i => (u i).bind x) b ↔ accepts (accepts S x) u b := by
  cases h : u b <;> simp [accepts, h]

theorem fixed (S : C → Prop) (x : A → Option C) (p : A → Prop)
    [DecidablePred p] (a : A) :
    accepts S (fun i => if p i then x i else none) a ↔
      YutaLang.Relation.residual (accepts S x) p a := by
  by_cases h : p a <;> simp [accepts, YutaLang.Relation.residual, h]

abbrev Family (C : Type) := (A : Type) → (A → Option C) → A → Prop

def coherent (R : Family C) : Prop :=
  ∀ (A B : Type) (x : A → Option C) (u : B → Option A) (b : B),
    R B (fun i => (u i).bind x) b ↔ accepts (R A x) u b

def recover (R : Family C) : C → Prop := R C some

theorem representation (R : Family C) :
    coherent R ↔ ∀ A x a, R A x a ↔ accepts (recover R) x a := by
  constructor
  · intro h A x a
    simpa [recover] using h C A some x a
  · intro h A B x u b
    have eq : R A x = accepts (recover R) x := funext fun a => propext (h A x a)
    rw [h, eq]
    exact stages _ _ _ _

theorem illegal (R : Family C) (h : coherent R)
    (x : A → Option C) (a : A) (e : x a = none) : ¬ R A x a := by
  rw [(representation R).mp h]
  simp [accepts, e]

theorem uniqueSpec (R : Family C) (S : C → Prop)
    (h : ∀ A x a, R A x a ↔ accepts S x a) (c : C) :
    recover R c ↔ S c := by
  simpa [recover, accepts] using h C some c

-- D is a proposed contract for other contributors. Its independence
-- from the target R is essential when interpreting this judgment.
def viable (D R : A → Prop) := ∃ a, D a ∧ R a
def safe (D R : A → Prop) := ∀ a, D a → R a
def inhabited (D : A → Prop) := ∃ a, D a

theorem usable (D R : A → Prop) (h : safe D R) :
    viable D R ↔ inhabited D :=
  ⟨fun ⟨a,d,_⟩ => ⟨a,d⟩,fun ⟨a,d⟩ => ⟨a,d,h a d⟩⟩

-- A property already holds for every legal extension, independently
-- of whether that extension will meet the ultimate specification.
theorem stable (D P : A → Prop) (h : safe D P)
    (D' : B → Prop) (u : B → A) (legal : ∀ b, D' b → D (u b)) :
    safe D' (P ∘ u) := fun b d => h _ (legal b d)

-- A supplier chooses b within contract D. A later builder can observe b
-- and must supply a well-typed continuation. The type itself may depend on b.
theorem handoff {F : B → Type} (D : B → Prop) (K R : (b : B) → F b → Prop) :
    (inhabited D ∧ (∀ b, D b → inhabited (K b)) ∧
      (∀ b, D b → safe (K b) (R b))) ↔
    (inhabited D ∧ ∀ b, D b → viable (K b) (R b) ∧ safe (K b) (R b)) := by
  constructor
  · rintro ⟨d,k,h⟩
    exact ⟨d, fun b hb => ⟨(usable _ _ (h b hb)).mpr (k b hb), h b hb⟩⟩
  · rintro ⟨d,h⟩
    exact ⟨d,fun b hb => (usable _ _ (h b hb).2).mp (h b hb).1,
      fun b hb => (h b hb).2⟩

-- Joint feasibility can conceal an allowed first choice that gets stuck.
theorem stuck :
    (∃ a b : Bool, a = true ∧ b = true) ∧
    ¬ (∀ a : Bool, ∃ b : Bool, a = true ∧ b = true) := by decide

theorem possibleButUnsafe : viable (fun _ : Bool => True) (· = true) ∧
    ¬ safe (fun _ : Bool => True) (· = true) :=
  ⟨⟨true,trivial,rfl⟩,fun h => Bool.false_ne_true (h false trivial)⟩

theorem vacuous (R : A → Prop) :
    safe (fun _ => False) R ∧ ¬ viable (fun _ => False) R :=
  ⟨fun _ h => False.elim h, fun ⟨_,h,_⟩ => h⟩

-- Identical completed observations cannot encode different edit histories.
theorem forgottenHistory :
    ¬ ∃ S : Unit → Prop, ∀ b : Bool,
      (b = true ↔ accepts S (fun _ => some ()) b) := by
  rintro ⟨S,h⟩
  exact Bool.false_ne_true ((h false).mpr ((h true).mp rfl))

end OpenCorrectness
