import K2.ConvertCheck

/-! Demand and runtime skeleton follow the same exposed Pi. -/
namespace Yuta.K2.Conv
open K1 Mixed

def live : Mode → Bool
  | .linear | .reuse => true
  | .erased | .ghostReuse => false

section Visibility
variable {n : Nat} {G : Env n} {v : Demand n}

def Visible (G : Env n) (v : Demand n) :=
  ∀ i, live (G i) = false → (v i).get 1 = 0

theorem splitFree : Free G v ↔ Dup G v ∧ Visible G v := by
  constructor
  · intro h
    refine ⟨fun i => h i 0,fun i e => (h i 1).resolve_left ?_⟩
    generalize G i = b at *
    cases b <;> first | decide | contradiction
  · rintro ⟨dup,vis⟩ i c
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
    · exact dup i
    cases h : G i with
    | linear => right; rw [dup.zero i (.inl h)]; rfl
    | erased => exact .inr (vis i (by rw [h]; rfl))
    | ghostReuse => exact .inr (vis i (by rw [h]; rfl))
    | reuse => exact .inl rfl

theorem visibleUpper (h : Below v (hi ∘ G)) : Visible G v := by
  intro i e
  have a := h i 1
  simp only [Function.comp_apply] at a
  generalize G i = b at *
  generalize (v i).get 1 = x at *
  cases b <;> cases x <;> first | rfl | contradiction

theorem bodyVisible {v : Demand (n+1)} {b : Mode} (h : Visible G (outer v))
    (w : Within b (v 0)) : Visible (extendEnv b G) v := by
  intro i
  cases i using Fin.cases with
  | succ j => exact h j
  | zero =>
    change live b = false → (v 0).get 1 = 0
    intro e
    have a := (w 1).2
    generalize (v 0).get 1 = x at *
    cases b <;> cases x <;> first | rfl | contradiction

theorem appVisible {u : Demand n} {b : Mode} (h : Visible G (combine b u v)) :
    Visible G u ∧ (live b = true → Visible G v) := by
  have scalar (a x : Q) (e : a + (hi b).get 1 * x = 0) :
      a = 0 ∧ (live b = true → x = 0) := by
    cases b <;> cases a <;> cases x <;> first | decide | contradiction
  exact ⟨fun i e => (scalar _ _ (h i e)).1,fun l i e => (scalar _ _ (h i e)).2 l⟩

end Visibility

inductive Plan : Nat → Type where
  | typeOnly : Plan n
  | var (i : Fin n) : Plan n
  | bind (keep : Bool) (body : Plan (n+1)) : Plan n
  | app (f x : Plan n) : Plan n

def applyPlan (b : Mode) (f x : Plan n) := if live b then Plan.app f x else f

inductive Flow : {n : Nat} → Ctx n → Term n → Demand n → Plan n → Prop where
  | univ : Flow Γ (.univ i) (fun _ => 0) .typeOnly
  | pi : Flow Γ (.pi k b A B) (fun _ => 0) .typeOnly
  | var (i) : Flow Γ (.var i) (basis i) (.var i)
  | lam : Flow (.bind Γ b A) t v p → Within b (v 0) →
      (k = .many → Dup (modes Γ) (outer v)) →
      Flow Γ (.lam k b A t) (outer v) (.bind (live b) p)
  | app : Typed Γ f F → Path F (.pi k b A B) → Flow Γ f u p → Flow Γ x v q →
      Flow Γ (.app f x) (combine b u v) (applyPlan b p q)

-- A successful subtree scan still carries outstanding runtime demand.
-- Only check discharges the full context, after scaling at applications.
def scan (fuel : Nat) {n : Nat} (Γ : Ctx n) : Term n → Option (Demand n × Plan n)
  | .univ _ | .pi .. => some (fun _ => 0,.typeOnly)
  | .var i => some (basis i,.var i)
  | .lam k b a t =>
    match scan fuel (.bind Γ b a) t with
    | none => none
    | some (v,p) =>
      if Within b (v 0) ∧ (k = .many → Dup (modes Γ) (outer v)) then
        some (outer v,.bind (live b) p)
      else none
  | .app f x =>
    match infer fuel Γ f, scan fuel Γ f, scan fuel Γ x with
    | some F, some (u,p), some (v,q) =>
      match reduce fuel F with
      | .pi _ b _ _ => some (combine b u v,applyPlan b p q)
      | _ => none
    | _, _, _ => none

variable {n fuel : Nat} {Γ : Ctx n} {t A : Term n} {d : Demand n} {p : Plan n}

theorem scanSound (e : scan fuel Γ t = some (d,p)) : Flow Γ t d p := by
  induction t with
  | univ => rw [scan] at e; cases e; exact .univ
  | pi => rw [scan] at e; cases e; exact .pi
  | var => rw [scan] at e; cases e; exact .var _
  | lam _ _ _ _ _ ih =>
    rw [scan] at e
    split at e <;> try contradiction
    split at e <;> try contradiction
    rename_i ok
    cases e
    exact .lam (ih ‹_›) ok.1 ok.2
  | app _ _ a x =>
    rw [scan] at e
    split at e <;> try contradiction
    split at e <;> try contradiction
    cases e; exact .app (sound ‹_›) (pathOf ‹_›) (a ‹_›) (x ‹_›)

theorem Flow.noLinearCapture {a : Term n} {body : Term (n+1)}
    (h : Flow Γ (.lam .many b a body) d p) (i : Fin n)
    (lin : modes Γ i = .linear ∨ modes Γ i = .erased) : d i = 0 := by
  cases h with
  | lam _ _ cap => exact (cap rfl).zero i lin

theorem Flow.retained {a : Term n} {body : Term (n+1)}
    (h : Flow Γ (.lam .many b a body) d p) (vis : Visible (modes Γ) d) :
    Repeatable (modes Γ) d := by
  cases h with
  | lam _ _ cap => exact (repeat_iff _ _).mpr (splitFree.mpr ⟨cap rfl,vis⟩)

def check (fuel : Nat) (Γ : Ctx n) (t : Term n) : Option (Term n × Plan n) := do
  guard (formed fuel Γ)
  let A ← infer fuel Γ t
  let (v,p) ← scan fuel Γ t
  guard (OK (modes Γ) v)
  return (A,p)

structure Accepted (Γ : Ctx n) (t A : Term n) (p : Plan n) : Prop where
  context : Context Γ
  typed : Typed Γ t A
  use : ∃ d, Flow Γ t d p ∧ OK (modes Γ) d

theorem checkSound (e : check fuel Γ t = some (A,p)) : Accepted Γ t A p := by
  unfold check at e
  cases ha : infer fuel Γ t <;> cases hs : scan fuel Γ t <;> simp [ha,hs,guard] at e
  rename_i pair
  obtain ⟨v,q⟩ := pair
  split at e <;> try contradiction
  rename_i ctx
  simp at e
  split at e <;> try contradiction
  rename_i ok
  cases e
  exact ⟨contextSound ctx,sound ha,_,scanSound hs,ok⟩

-- The expected type must itself be well formed before comparison.
def verify (fuel : Nat) (Γ : Ctx n) (t A : Term n) : Option (Plan n) :=
  match check fuel Γ t with
  | some (B,p) =>
    if isType fuel Γ A ∧ reduce fuel A = reduce fuel B then some p else none
  | none => none

theorem verifySound (e : verify fuel Γ t A = some p) :
    (∃ S i, Typed Γ A S ∧ Path S (.univ i)) ∧ ∃ B, Accepted Γ t B p ∧ Join A B := by
  unfold verify at e
  split at e <;> try contradiction
  split at e <;> try contradiction
  rename_i ok
  cases e
  exact ⟨typeSound ok.1,_,checkSound ‹_›,meets ok.2⟩

end Yuta.K2.Conv
