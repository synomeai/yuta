import K2.Conversion

namespace Yuta.K2.Conv
open Mixed

def Allows (u : Mode) (a : Term n) := ∃ z, Path a z ∧ permits u z = true

-- The application rule requires a common reduct, never an unchecked cast.
inductive Typed : {n : Nat} → Ctx n → Term n → Term n → Prop where
  | univ : Typed Γ (.univ i) (.univ (i+1))
  | var (i) : Typed Γ (.var i) (lookup Γ i)
  | pi : Typed Γ A S → Path S (.univ i) → Allows u A →
      Typed (.bind Γ u A) B T → Path T (.univ j) →
      Typed Γ (.pi k u A B) (.univ (max i j))
  | lam : Typed Γ A S → Path S (.univ i) → Allows u A →
      Typed (.bind Γ u A) t B → Typed Γ (.lam k u A t) (.pi k u A B)
  | app : Typed Γ f F → Path F (.pi k u A B) → Typed Γ x X → Join X A →
      Typed Γ (.app f x) (inst B x)

inductive Context : {n : Nat} → Ctx n → Prop where
  | nil : Context .nil
  | bind : Context Γ → Typed Γ A S → Path S (.univ i) → Allows u A → Context (.bind Γ u A)

variable {n : Nat} {Γ : Ctx n} {t A : Term n} {fuel : Nat}

def infer (fuel : Nat) {n : Nat} (Γ : Ctx n) : Term n → Option (Term n)
  | .var i => some (lookup Γ i)
  | .univ i => some (.univ (i+1))
  | .pi _ u a b => do
    let .univ i := reduce fuel (← infer fuel Γ a) | none
    guard (permits u (reduce fuel a))
    let .univ j := reduce fuel (← infer fuel (.bind Γ u a) b) | none
    return .univ (max i j)
  | .lam k u a t => do
    let .univ _ := reduce fuel (← infer fuel Γ a) | none
    guard (permits u (reduce fuel a))
    return .pi k u a (← infer fuel (.bind Γ u a) t)
  | .app f x => do
    let .pi _ _ a b := reduce fuel (← infer fuel Γ f) | none
    guard (reduce fuel (← infer fuel Γ x) = reduce fuel a)
    return inst b x

theorem pathOf {z : Term n} (h : reduce fuel A = z) : Path A z := h ▸ reduces fuel A

theorem sound (e : infer fuel Γ t = some A) : Typed Γ t A := by
  induction t with
  | univ => simp [infer] at e; subst A; exact .univ
  | var => simp [infer] at e; subst A; exact .var _
  | pi k u a b ia ib =>
    rw [infer] at e
    cases ha : infer fuel Γ a <;> simp [ha] at e
    split at e <;> try contradiction
    cases hb : infer fuel (.bind Γ u a) b <;> simp [hb,guard] at e
    split at e <;> try contradiction
    simp at e
    split at e <;> try contradiction
    cases e
    exact .pi (ia ha) (pathOf ‹_›) ⟨_,reduces _ _,‹_›⟩ (ib hb) (pathOf ‹_›)
  | lam k u a b ia ib =>
    rw [infer] at e
    cases ha : infer fuel Γ a <;> simp [ha] at e
    split at e <;> try contradiction
    cases hb : infer fuel (.bind Γ u a) b <;> simp [hb,guard] at e
    split at e <;> try contradiction
    cases e
    exact .lam (ia ha) (pathOf ‹_›) ⟨_,reduces _ _,‹_›⟩ (ib hb)
  | app f x l r =>
    rw [infer] at e
    cases hf : infer fuel Γ f <;> simp [hf] at e
    split at e <;> try contradiction
    cases hx : infer fuel Γ x <;> simp [hx,guard] at e

    split at e <;> try contradiction
    cases e
    exact .app (l hf) (pathOf ‹_›) (r hx) (meets ‹_›)

def isType (fuel : Nat) (Γ : Ctx n) (a : Term n) : Bool :=
  match infer fuel Γ a with
  | some s => match reduce fuel s with
    | .univ _ => true
    | _ => false
  | none => false

theorem typeSound (e : isType fuel Γ A = true) :
    ∃ S i, Typed Γ A S ∧ Path S (.univ i) := by
  unfold isType at e
  split at e <;> try contradiction
  split at e <;> try contradiction
  exact ⟨_,_,sound ‹_›,pathOf ‹_›⟩

def formed (fuel : Nat) : {n : Nat} → Ctx n → Bool
  | _, .nil => true
  | _, .bind g b a => formed fuel g && isType fuel g a && permits b (reduce fuel a)

theorem contextSound (e : formed fuel Γ = true) : Context Γ := by
  induction Γ with
  | nil => exact .nil
  | bind _ _ _ ih =>
    simp only [formed,Bool.and_eq_true] at e
    obtain ⟨_,_,t,r⟩ := typeSound e.1.2
    exact .bind (ih e.1.1) t r ⟨_,reduces _ _,e.2⟩

end Yuta.K2.Conv
