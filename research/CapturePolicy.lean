import research.LegacyCapture

/-! The phase-aware reference model and the migration proofs. -/
namespace Yuta.K2.Probe
open Mixed K1
open Conv (Plan live applyPlan Visible splitFree visibleUpper bodyVisible appVisible)
variable {n : Nat} {v : Demand n}

-- false: Local everywhere. true: additionally check runtime visibility
-- at each retained closure. Erased arguments switch off this extra check.
def scan (fuel : Nat) {n : Nat} (active : Bool) (Γ : Ctx n) :
    Term n → Option (Demand n × Plan n)
  | .univ _ | .pi .. => some (fun _ => 0,.typeOnly)
  | .var i => some (basis i,.var i)
  | .lam k b a t =>
    match scan fuel active (.bind Γ b a) t with
    | none => none
    | some (u,p) =>
      if Within b (u 0) ∧ (k = .many → Dup (modes Γ) (outer u)) ∧
          (active = true → k = .many → Free (modes Γ) (outer u)) then
        some (outer u,.bind (live b) p)
      else none
  | .app f x =>
    match Conv.infer fuel Γ f with
    | some F =>
      match reduce fuel F with
      | .pi _ b _ _ =>
        match scan fuel active Γ f, scan fuel (active && live b) Γ x with
        | some (u,p), some (w,q) => some (combine b u w,applyPlan b p q)
        | _, _ => none
      | _ => none
    | none => none

variable {Γ : Ctx n} {t : Term n} {p : Plan n} {fuel : Nat}

theorem localToPhase (ok : scan fuel false Γ t = some (v,p)) (vis : Visible (modes Γ) v) :
    scan fuel true Γ t = some (v,p) := by
  induction t with
  | univ | var | pi => exact ok
  | lam k b a t _ ih =>
    rw [scan] at ok ⊢
    split at ok <;> try contradiction
    rename_i u q ht
    split at ok <;> try contradiction
    rename_i good
    cases ok
    have body := bodyVisible vis good.1
    rw [ih ht body]
    simp only
    have free : k = .many → Free (modes Γ) (outer u) :=
      fun e => splitFree.mpr ⟨good.2.1 e,vis⟩
    split
    · rfl
    · exact False.elim (by apply_assumption; exact ⟨good.1,good.2.1,fun _ => free⟩)
  | app f x l r =>
    rw [scan] at ok ⊢
    split at ok <;> try contradiction
    rename_i F hf
    split at ok <;> try contradiction
    rename_i k b a B head
    split at ok <;> try contradiction
    rename_i u s w z left right
    cases ok
    obtain ⟨vf,vx⟩ := appVisible vis
    have arg : scan fuel (true && live b) Γ x = some (w,z) := by
      cases e : live b with
      | true => exact r right (vx e)
      | false => exact right
    rw [l left vf,arg]

theorem phaseToLocal {phase : Bool} (ok : scan fuel phase Γ t = some (v,p)) :
    scan fuel false Γ t = some (v,p) := by
  induction t generalizing phase with
  | univ | var | pi => exact ok
  | lam k b a t _ ih =>
    rw [scan] at ok ⊢
    split at ok <;> try contradiction
    rename_i u q ht
    split at ok <;> try contradiction
    rename_i good
    cases ok
    rw [ih ht]
    simp [good.1]; exact good.2.1
  | app f x l r =>
    rw [scan] at ok ⊢
    split at ok <;> try contradiction
    rename_i F hf
    split at ok <;> try contradiction
    rename_i k b a B head
    split at ok <;> try contradiction
    rename_i u s w z left right
    cases ok
    simp only [l left,r right,Bool.false_and]

def Pass (fuel : Nat) (phase : Bool) (Γ : Ctx n) (t : Term n) (v : Demand n) (p : Plan n) :=
  scan fuel phase Γ t = some (v,p) ∧ OK (modes Γ) v

theorem samePass : Pass fuel false Γ t v p ↔ Pass fuel true Γ t v p :=
  ⟨fun h => ⟨localToPhase h.1 (visibleUpper h.2.2),h.2⟩,
   fun h => ⟨phaseToLocal h.1,h.2⟩⟩

theorem legacyToLocal (ok : Legacy.scan fuel Γ t = some (v,p)) :
    scan fuel false Γ t = some (v,p) := by
  induction t with
  | univ | var | pi => exact ok
  | lam k b a t _ ih =>
    rw [Legacy.scan] at ok
    rw [scan]
    split at ok <;> try contradiction
    rename_i u q ht
    split at ok <;> try contradiction
    rename_i good
    cases ok
    rw [ih ht]
    simp [good.1]
    exact fun e => (splitFree.mp (good.2 e)).1
  | app f x l r =>
    rw [Legacy.scan] at ok
    split at ok <;> try contradiction
    rename_i F u s w z hf left right
    split at ok <;> try contradiction
    rename_i k b a B head
    cases ok
    simp only [scan,hf,head,l left,r right,Bool.false_and]

def check (fuel : Nat) (phase : Bool) (Γ : Ctx n) (t : Term n) :
    Option (Term n × Plan n) := do
  guard (Conv.formed fuel Γ)
  let A ← Conv.infer fuel Γ t
  let (d,p) ← scan fuel phase Γ t
  guard (OK (modes Γ) d)
  return (A,p)

def compile (fuel : Nat) (phase : Bool) (Γ : Ctx n) (t : Term n) := do
  let (_,p) ← check fuel phase Γ t
  Conv.emit (Conv.layout Γ) p

private def finish (G : Env n) (x : Option (Demand n × Plan n)) : Option (Plan n) := do
  let (d,p) ← x
  guard (OK G d)
  return p

private theorem finishExact {x : Option (Demand n × Plan n)} :
    finish G x = some p ↔ ∃ d, x = some (d,p) ∧ OK G d := by
  cases x with
  | none => simp [finish]
  | some q =>
    obtain ⟨d,r⟩ := q
    by_cases h : OK G d <;> simp [finish,guard,h,and_assoc]
    change (none : Option (Plan n)) ≠ some p
    simp

private theorem sameFinish :
    finish (modes Γ) (scan fuel false Γ t) = finish (modes Γ) (scan fuel true Γ t) := by
  have agree (q : Plan n) :
      finish (modes Γ) (scan fuel false Γ t) = some q ↔
      finish (modes Γ) (scan fuel true Γ t) = some q := by
    rw [finishExact,finishExact]
    exact exists_congr fun _ => samePass
  cases h : finish (modes Γ) (scan fuel false Γ t) with
  | some q => exact ((agree q).mp h).symm
  | none =>
    cases e : finish (modes Γ) (scan fuel true Γ t) with
    | none => rfl
    | some q => rw [h] at agree; exact (agree q).mpr e

theorem sameCheck : check fuel false Γ t = check fuel true Γ t := by
  have eq (phase : Bool) : check fuel phase Γ t = (do
      guard (Conv.formed fuel Γ)
      let A ← Conv.infer fuel Γ t
      let p ← finish (modes Γ) (scan fuel phase Γ t)
      return (A,p)) := by
    unfold check finish
    cases scan fuel phase Γ t with
    | none => rfl
    | some pair =>
      obtain ⟨d,r⟩ := pair
      by_cases h : OK (modes Γ) d <;> simp [guard,h]
      rfl
  rw [eq false,eq true,sameFinish]

theorem localScan : scan fuel false Γ t = Conv.scan fuel Γ t := by
  induction t with
  | univ | var | pi => rfl
  | lam k b a t _ ih =>
    rw [scan,Conv.scan,ih]
    cases Conv.scan fuel (.bind Γ b a) t <;> simp
  | app f x l r =>
    simp only [scan,Conv.scan,Bool.false_and,l,r]
    cases Conv.infer fuel Γ f with
    | none => rfl
    | some F =>
      simp only
      cases e : reduce fuel F <;> cases Conv.scan fuel Γ f <;> cases Conv.scan fuel Γ x <;> first | rfl | simp [e]

theorem localCheck : check fuel false Γ t = Conv.check fuel Γ t := by
  unfold check Conv.check
  rw [localScan]

theorem phaseEquivalent : Conv.check fuel Γ t = check fuel true Γ t :=
  localCheck.symm.trans sameCheck

theorem legacyPreserved {A : Term n} (e : Legacy.check fuel Γ t = some (A,p)) :
    Conv.check fuel Γ t = some (A,p) := by
  rw [← localCheck]
  unfold Legacy.check at e
  unfold check
  cases ha : Conv.infer fuel Γ t <;> cases hs : Legacy.scan fuel Γ t <;>
    simp [ha,hs,guard] at e
  rename_i pair
  obtain ⟨d,q⟩ := pair
  rw [legacyToLocal hs]
  simpa [guard] using e

end Yuta.K2.Probe
