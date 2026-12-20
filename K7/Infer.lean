import K7.Typing

namespace Yuta.K7
deriving instance DecidableEq for Term

abbrev View := {n : Nat} → Term n → Term n
def exactView : View := fun t => t
def inferWith (view : View) {n : Nat} (Γ : Ctx n) : Term n → Option (Term n)
  | .univ i => some (.univ (i+1))
  | .var i => some (lookup Γ i)
  | .pi _ b A B =>
    match view <$> (inferWith view Γ A), view <$> (inferWith view (.bind Γ b A) B) with
    | some (.univ i), some (.univ j) => some (.univ (max i j))
    | _, _ => none
  | .lam k b A t =>
    match view <$> (inferWith view Γ A), inferWith view (.bind Γ b A) t with
    | some (.univ _), some B => some (.pi k b A B)
    | _, _ => none
  | .app f x =>
    match view <$> (inferWith view Γ f), view <$> (inferWith view Γ x) with
    | some (.pi _ _ A B), some C => if C = view A then some (inst B x) else none
    | _, _ => none

  | .sigma b _ A B =>
    match view <$> inferWith view Γ A, view <$> inferWith view (.bind Γ b A) B with
    | some (.univ i), some (.univ j) => some (.univ (max i j))
    | _, _ => none
  | .pack S x y =>
    match view S, view <$> inferWith view Γ S, inferWith view Γ x, inferWith view Γ y with
    | .sigma _ _ A B, some (.univ _), some X, some Y =>
      if view X = view A ∧ view Y = view (inst B x) then some S else none
    | _, _, _, _ => none
  | .split r M t =>
    match view <$> inferWith view Γ r with
    | some (.sigma b c A B) =>
      let S := Term.sigma b c A B
      match view <$> inferWith view (.bind Γ .linear S) M,
          inferWith view (.bind (.bind Γ b A) c B) t with
      | some (.univ _), some T => if view T = view (expose S M) then some (inst M r) else none
      | _, _ => none
    | _ => none

def infer {n : Nat} := @inferWith exactView n

variable {n : Nat} {Γ : Ctx n} {t A : Term n}

theorem exactMap (o : Option (Term n)) : (exactView <$> o) = o := by cases o <;> rfl

theorem complete (h : Has Γ t A) : infer Γ t = some A := by
  unfold infer
  induction h <;> rw [inferWith] <;> simp only [exactMap,exactView, *] <;> simp

private theorem fromGuard {p : Prop} [Decidable p] {u v : Term n}
    (e : (if p then some u else none) = some v) : p ∧ u = v := by
  split at e <;> simp_all

theorem sound (e : infer Γ t = some A) : Has Γ t A := by
  unfold infer at e
  induction t with
  | univ => simp only [inferWith,Option.some.injEq] at e; subst A; exact .univ
  | var => simp only [inferWith,Option.some.injEq] at e; subst A; exact .var _
  | sigma _ _ _ _ l r =>
    rw [inferWith] at e; simp only [exactMap] at e
    split at e <;> try contradiction
    cases e; exact .sigma (l ‹_›) (r ‹_›)
  | pi _ _ _ _ l r =>
    rw [inferWith] at e; simp only [exactMap] at e
    split at e <;> try contradiction
    cases e; exact .pi (l ‹_›) (r ‹_›)
  | lam _ _ _ _ l r =>
    rw [inferWith] at e; simp only [exactMap] at e
    split at e <;> try contradiction
    cases e; exact .lam (l ‹_›) (r ‹_›)
  | app _ _ l r =>
    rw [inferWith] at e; simp only [exactMap,exactView] at e
    split at e <;> try contradiction
    have e := fromGuard e
    obtain ⟨rfl,rfl⟩ := e
    exact .app (l ‹_›) (r ‹_›)

  | pack S x y ty a b =>
    rw [inferWith] at e; simp only [exactMap,exactView] at e
    split at e <;> try contradiction
    have e := fromGuard e
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
    exact .pack (ty ‹_›) (a ‹_›) (b ‹_›)
  | split r M t a b c =>
    rw [inferWith] at e; simp only [exactMap,exactView] at e
    split at e <;> try contradiction
    split at e <;> try contradiction
    have e := fromGuard e
    obtain ⟨rfl,rfl⟩ := e
    exact .split (a ‹_›) (b ‹_›) (c ‹_›)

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

end Yuta.K7
