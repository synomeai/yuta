import K2.ConvertCheck

/-! Demand and runtime skeleton follow the same exposed Pi. -/
namespace Yuta.K2.Conv
open K1 Mixed

def live : Mode → Bool
  | .linear | .reuse => true
  | .erased | .ghostReuse => false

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
      (k = .many → Repeatable (modes Γ) (outer v)) →
      Flow Γ (.lam k b A t) (outer v) (.bind (live b) p)
  | app : Typed Γ f F → Path F (.pi k b A B) → Flow Γ f u p → Flow Γ x v q →
      Flow Γ (.app f x) (combine b u v) (applyPlan b p q)

def scan (fuel : Nat) {n : Nat} (Γ : Ctx n) : Term n → Option (Demand n × Plan n)
  | .univ _ | .pi .. => some (fun _ => 0,.typeOnly)
  | .var i => some (basis i,.var i)
  | .lam k b a t =>
    match scan fuel (.bind Γ b a) t with
    | none => none
    | some (v,p) =>
      if Within b (v 0) ∧ (k = .many → Free (modes Γ) (outer v)) then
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
    exact .lam (ih ‹_›) ok.1 (fun h => (repeat_iff _ _).mpr (ok.2 h))
  | app _ _ a x =>
    rw [scan] at e
    split at e <;> try contradiction
    split at e <;> try contradiction
    cases e; exact .app (sound ‹_›) (pathOf ‹_›) (a ‹_›) (x ‹_›)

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
