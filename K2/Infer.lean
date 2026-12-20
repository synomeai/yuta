import K2.Typing

namespace Yuta.K2
deriving instance DecidableEq for Term

def infer {n : Nat} (Γ : Ctx n) : Term n → Option (Term n)
  | .univ i => some (.univ (i+1))
  | .var i => some (lookup Γ i)
  | .pi _ b A B =>
    match infer Γ A, infer (.bind Γ b A) B with
    | some (.univ i), some (.univ j) => some (.univ (max i j))
    | _, _ => none
  | .lam k b A t =>
    match infer Γ A, infer (.bind Γ b A) t with
    | some (.univ _), some B => some (.pi k b A B)
    | _, _ => none
  | .app f x =>
    match infer Γ f, infer Γ x with
    | some (.pi _ _ A B), some C => if C = A then some (inst B x) else none
    | _, _ => none

variable {n : Nat} {Γ : Ctx n} {t A : Term n}

theorem complete (h : Has Γ t A) : infer Γ t = some A := by
  induction h <;> simp [infer, *]

theorem sound (e : infer Γ t = some A) : Has Γ t A := by
  induction t with
  | univ => simp only [infer,Option.some.injEq] at e; subst A; exact .univ
  | var => simp only [infer,Option.some.injEq] at e; subst A; exact .var _
  | pi _ _ _ _ l r =>
    rw [infer] at e
    split at e <;> try contradiction
    cases e; exact .pi (l ‹_›) (r ‹_›)
  | lam _ _ _ _ l r =>
    rw [infer] at e
    split at e <;> try contradiction
    cases e; exact .lam (l ‹_›) (r ‹_›)
  | app _ _ l r =>
    rw [infer] at e
    split at e <;> try contradiction
    split at e <;> try contradiction
    subst_vars; cases e; exact .app (l ‹_›) (r ‹_›)

theorem unique (h : Has Γ t A) (k : Has Γ t B) : A = B :=
  Option.some.inj ((complete h).symm.trans (complete k))

def formed : {n : Nat} → Ctx n → Bool
  | _, .nil => true
  | _, .bind g _ a => formed g && match infer g a with
    | some (.univ _) => true
    | _ => false

theorem formed_exact : formed Γ = true ↔ WF Γ := by
  induction Γ with
  | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
  | bind g b a ih =>
    rw [formed,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨w,e⟩
      split at e <;> try contradiction
      exact .bind w (sound ‹_›)
    · intro h
      cases h with
      | bind w t => exact ⟨w,by rw [complete t]⟩

def checkType (Γ : Ctx n) (t : Term n) := if formed Γ then infer Γ t else none

theorem checkType_exact : checkType Γ t = some A ↔ Checked Γ t A := by
  unfold checkType Checked
  rw [← formed_exact]
  split
  · simp [*,show infer Γ t = some A ↔ Has Γ t A from ⟨sound,complete⟩]
  · simp [*]

end Yuta.K2
