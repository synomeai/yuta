import K2

/-! Comparison only. Neither checker replaces Conv.check. -/
namespace Yuta.K2.Probe
open Mixed K1
open Conv (Plan live applyPlan)
variable {n : Nat}

-- Local duplicability. The original two-channel demand is never masked.
def Dup (G : Env n) (v : Demand n) :=
  ∀ i, (hi (G i)).get 0 = .many ∨ (v i).get 0 = 0

def Visible (G : Env n) (v : Demand n) :=
  ∀ i, live (G i) = false → (v i).get 1 = 0

instance (G : Env n) (v : Demand n) : Decidable (Dup G v) := by unfold Dup; infer_instance

variable {G : Env n} {v : Demand n}

theorem Dup.zero (h : Dup G v) (i : Fin n) (lin : G i = .linear ∨ G i = .erased) :
    v i = 0 := by
  have z := (h i).resolve_left (by rcases lin with e|e <;> rw [e] <;> decide)
  apply Grade.ext
  intro c
  have ord := (v i).ordered 0 c (by omega)
  rw [z] at ord
  generalize (v i).get c = x at *
  cases x <;> first | rfl | contradiction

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

-- If a parameter can be repeated, a well-budgeted application cannot
-- supply an argument consuming a linear slot. This uses consumption only.
theorem argumentDup {u : Demand n} {b : Mode} (many : (hi b).get 0 = .many)
    (h : Below (combine b u v) (hi ∘ G)) : Dup G v := by
  intro i
  have a : rank ((u i).get 0 + (hi b).get 0 * (v i).get 0) ≤ rank ((hi (G i)).get 0) := h i 0
  rw [many] at a
  generalize (u i).get 0 = x at *
  generalize (v i).get 0 = y at *
  generalize (hi (G i)).get 0 = z at *
  cases x <;> cases y <;> cases z <;> first | decide | contradiction

-- Substituting into a reusable closure: either the bound variable was
-- linear and cannot be captured, or its image must be duplicable.
theorem captureSub {u : Demand (n+1)} {b : Mode}
    (h : Dup (extendEnv b G) u) (image : (hi b).get 0 = .many → Dup G v) :
    Dup G (fun i => u i.succ + u 0 * v i) := by
  intro i
  rcases h i.succ with free|zero
  · exact .inl free
  · rcases h 0 with many|absent
    · rcases image many i with allow|z
      · exact .inl allow
      · right
        change (u i.succ).get 0 + (u 0).get 0 * (v i).get 0 = 0
        rw [zero,z,Rig.mc _ 0,Rig.zm,Rig.za]
    · right
      change (u i.succ).get 0 + (u 0).get 0 * (v i).get 0 = 0
      rw [zero,absent,Rig.zm,Rig.za]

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

theorem legacyToLocal (ok : Conv.scan fuel Γ t = some (v,p)) :
    scan fuel false Γ t = some (v,p) := by
  induction t with
  | univ | var | pi => exact ok
  | lam k b a t _ ih =>
    rw [Conv.scan] at ok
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
    rw [Conv.scan] at ok
    split at ok <;> try contradiction
    rename_i F u s w z hf left right
    split at ok <;> try contradiction
    rename_i k b a B head
    cases ok
    simp only [scan,hf,head,l left,r right,Bool.false_and]

-- Keep the effect of erasure observable: identical execution layouts on
-- the support of the demand give identical code, including failure.
theorem agree {m : Nat} (ok : scan fuel false Γ t = some (v,p))
    (ρ τ : Conv.Layout n m) (same : ∀ i, (v i).get 1 ≠ 0 → ρ i = τ i) :
    Conv.emit ρ p = Conv.emit τ p := by
  induction t generalizing m with
  | univ | pi => rw [scan] at ok; cases ok; rfl
  | var i =>
    rw [scan] at ok; cases ok
    have e := same i (by simp only [basis,ite_true]; exact (show (1 : Q) ≠ 0 by decide))
    simp [Conv.emit,e]
  | lam k b a t _ ih =>
    rw [scan] at ok
    split at ok <;> try contradiction
    rename_i u q ht
    split at ok <;> try contradiction
    cases ok
    cases e : live b with
    | true =>
      simp only [Conv.emit]
      apply congrArg (Option.map Conv.Code.lam)
      apply ih ht
      intro i
      cases i using Fin.cases with
      | zero => exact fun _ => rfl
      | succ j => exact fun ne => congrArg (Option.map Fin.succ) (same j ne)
    | false =>
      simp only [Conv.emit]
      apply ih ht
      intro i
      cases i using Fin.cases with
      | zero => exact fun _ => rfl
      | succ j => exact same j
  | app f x l r =>
    rw [scan] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i k b a B head
    split at ok <;> try contradiction
    rename_i u s w z left right
    cases ok
    have splitZero (a x : Q) (e : a + (hi b).get 1 * x = 0) :
        a = 0 ∧ (live b = true → x = 0) := by
      cases b <;> cases a <;> cases x <;> first | decide | contradiction
    have z (i : Fin _) (e : (combine b u w i).get 1 = 0) :=
      splitZero ((u i).get 1) ((w i).get 1) e
    have ef := l left ρ τ (fun i ne => same i fun e => ne (z i e).1)
    unfold applyPlan
    split
    · rename_i hb
      have ex := r right ρ τ (fun i ne => same i fun e => ne ((z i e).2 hb))
      simp only [Conv.emit,ef,ex]
    · exact ef

theorem noninterference {m : Nat} (h : Pass fuel false Γ t v p)
    (ρ τ : Conv.Layout n m) (same : ∀ i, live (modes Γ i) = true → ρ i = τ i) :
    Conv.emit ρ p = Conv.emit τ p := by
  apply agree h.1
  intro i ne
  apply same
  cases e : live (modes Γ i) with
  | true => rfl
  | false => exact False.elim (ne (visibleUpper h.2.2 i e))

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

theorem legacyPreserved {A : Term n} (e : Conv.check fuel Γ t = some (A,p)) :
    check fuel false Γ t = some (A,p) := by
  unfold Conv.check at e
  unfold check
  cases ha : Conv.infer fuel Γ t <;> cases hs : Conv.scan fuel Γ t <;>
    simp [ha,hs,guard] at e
  rename_i pair
  obtain ⟨d,q⟩ := pair
  rw [legacyToLocal hs]
  simpa [guard] using e

end Yuta.K2.Probe
