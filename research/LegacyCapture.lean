import K2

/-! Pre-K2f capture policy, retained only to reproduce the counterexample.
    Shares the conversion and projection machinery with the current kernel. -/
namespace Yuta.K2.Legacy
open K1 Mixed
open Conv (Plan live applyPlan Typed Context)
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
    match Conv.infer fuel Γ f, scan fuel Γ f, scan fuel Γ x with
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
    cases e; exact .app (Conv.sound ‹_›) (Conv.pathOf ‹_›) (a ‹_›) (x ‹_›)

def check (fuel : Nat) (Γ : Ctx n) (t : Term n) : Option (Term n × Plan n) := do
  guard (Conv.formed fuel Γ)
  let A ← Conv.infer fuel Γ t
  let (v,p) ← scan fuel Γ t
  guard (OK (modes Γ) v)
  return (A,p)

structure Accepted (Γ : Ctx n) (t A : Term n) (p : Plan n) : Prop where
  context : Context Γ
  typed : Typed Γ t A
  use : ∃ d, Flow Γ t d p ∧ OK (modes Γ) d

theorem checkSound (e : check fuel Γ t = some (A,p)) : Accepted Γ t A p := by
  unfold check at e
  cases ha : Conv.infer fuel Γ t <;> cases hs : scan fuel Γ t <;> simp [ha,hs,guard] at e
  rename_i pair
  obtain ⟨v,q⟩ := pair
  split at e <;> try contradiction
  rename_i ctx
  simp at e
  split at e <;> try contradiction
  rename_i ok
  cases e
  exact ⟨Conv.contextSound ctx,Conv.sound ha,_,scanSound hs,ok⟩

def compile (fuel : Nat) (Γ : Ctx n) (t : Term n) : Option (Conv.Code (Conv.width Γ)) := do
  let (_,p) ← check fuel Γ t
  Conv.emit (Conv.layout Γ) p

theorem compileSound (e : compile fuel Γ t = some c) :
    ∃ A p, Accepted Γ t A p ∧ Conv.emit (Conv.layout Γ) p = some c := by
  unfold compile at e
  cases h : check fuel Γ t with
  | none => simp [h] at e
  | some pair =>
    obtain ⟨a,q⟩ := pair
    exact ⟨_,_,checkSound h,by simpa [h] using e⟩

end Yuta.K2.Legacy
