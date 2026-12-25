import YutaRun.Ready

namespace YutaRun.Guarantees
open YutaCore YutaUsage Meaning Readiness Binding

variable {g : List Value} {c : Code} {v : Value} {P : Value → Prop}

abbrev timeout : E Value := .error "execution budget exhausted"

def Safe (g : List Value) (c : Code) :=
  ∀ k, eval k g c = timeout ∨ ∃ x, eval k g c = .ok x

def Ensures (g : List Value) (c : Code) (P : Value → Prop) :=
  ∀ x, Runs g c x → P x

-- Finite completion includes faults, so safety remains a separate obligation.
def Halts (g : List Value) (c : Code) := ∃ k, eval k g c ≠ timeout

def Protects (g : List Value) (c : Code) (P : Value → Prop) :=
  ∀ k, eval k g c = timeout ∨ ∃ x, eval k g c = .ok x ∧ P x

theorem separate : Protects g c P ↔ Safe g c ∧ Ensures g c P := by
  constructor
  · intro h
    constructor
    · intro k
      rcases h k with u|⟨x,e,_⟩
      · exact .inl u
      · exact .inr ⟨x,e⟩
    · intro x r
      obtain ⟨k,hk⟩ := r.eventually
      rcases h k with u|⟨y,e,p⟩
      · rw [hk k (Nat.le_refl k)] at u; contradiction
      · exact unique (of_eval e) r ▸ p
  · rintro ⟨s,p⟩ k
    rcases s k with u|⟨x,e⟩
    · exact .inl u
    · exact .inr ⟨x,e,p x (of_eval e)⟩

-- Even small budgets cannot reveal an earlier VM fault on a successful run.
theorem prefix_ok (r : Runs g c v) (k : Nat) :
    eval k g c = timeout ∨ eval k g c = .ok v := by
  induction r generalizing k with
  | absent | lam => cases k <;> first | exact .inl rfl | exact .inr rfl
  | @slot _ _ x e l =>
    cases k with
    | zero => exact .inl rfl
    | succ => right; cases x <;> simp_all [eval,live,pure,Except.pure]
  | @app _ _ _ _ _ _ x _ _ _ mode _ f a b =>
    cases k with
    | zero => exact .inl rfl
    | succ k =>
      rw [eval]
      rcases f k with h|h
      · rw [h]; exact .inl rfl
      rw [h,← mode]
      rcases a k with e|e
      · rw [e]; exact .inl rfl
      rw [e]
      cases x <;> exact b k
  | pair _ _ a b =>
    cases k with
    | zero => exact .inl rfl
    | succ k =>
      rcases a k with h|h
      · rw [eval,h]; exact .inl rfl
      rcases b k with e|e
      · rw [eval,h,e]; exact .inl rfl
      · rw [eval,h,e]; exact .inr rfl
  | split _ _ a b =>
    cases k with
    | zero => exact .inl rfl
    | succ k =>
      rcases a k with h|h
      · rw [eval,h]; exact .inl rfl
      rw [eval,h]
      exact b k

theorem success : (∃ v, Runs g c v ∧ P v) ↔ Safe g c ∧ Ensures g c P ∧ Halts g c := by
  constructor
  · rintro ⟨x,r,p⟩
    obtain ⟨k,h⟩ := r.eventually
    refine ⟨fun n => (prefix_ok r n).imp_right (fun e => ⟨_,e⟩),
      fun y q => unique r q ▸ p,k,?_⟩
    rw [h k (Nat.le_refl k)]
    intro e; contradiction
  · rintro ⟨s,p,k,h⟩
    obtain ⟨x,e⟩ := (s k).resolve_left h
    exact ⟨_,of_eval e,p x (of_eval e)⟩

def Accepts : Ty → Value → Prop
  | .off, v => v = .absent
  | .data, v => live v = true
  | .pair a b, v => ∃ x y, v = .pair x y ∧ Accepts a x ∧ Accepts b y
  | .fn a b, v => ∃ c env, v = .closure a.on c env ∧
      ∀ x, Accepts a x → Protects (x::env) c (Accepts b)

theorem Accepts.mode {a : Ty} (h : Accepts a v) : live v = a.on := by
  cases a with
  | off => rw [Accepts] at h; subst v; rfl
  | data => exact h
  | pair | fn => rw [Accepts] at h; obtain ⟨_,_,rfl,_⟩ := h; rfl

def Fits (s : Scope) (g : List Value) := ∀ i, Accepts (s i) (read g i)

theorem Fits.push {s : Scope} {a x} (h : Fits s g) (v : Accepts a x) :
    Fits (cons a s) (x::g) := by
  intro i
  cases i with
  | zero => exact v
  | succ i => exact h i

theorem checked {s t} (h : Checks s c t) (env : Fits s g) :
    Protects g c (Accepts t) := by
  induction h generalizing g with
  | @var s i on =>
    intro k
    rcases prefix_ok (read_ok ((env i).mode.trans on)) k with e|e
    · exact .inl e
    · exact .inr ⟨_,e,env i⟩
  | absent =>
    intro k
    cases k with
    | zero => exact .inl rfl
    | succ => exact .inr ⟨_,rfl,rfl⟩
  | lam _ ih =>
    intro k
    cases k with
    | zero => exact .inl rfl
    | succ => exact .inr ⟨_,rfl,_,_,rfl,fun _ hx => ih (env.push hx)⟩
  | app _ _ f u =>
    intro k
    cases k with
    | zero => exact .inl rfl
    | succ k =>
      rcases f env k with h|⟨v,h,m⟩
      · rw [eval,h]; exact .inl rfl
      rw [Accepts] at m
      obtain ⟨_,_,rfl,call⟩ := m
      rcases u env k with e|⟨x,e,mx⟩
      · rw [eval,h,e]; exact .inl rfl
      rw [eval,h,e,← mx.mode]
      cases x <;> exact call _ mx k
  | pair _ _ a b =>
    intro k
    cases k with
    | zero => exact .inl rfl
    | succ k =>
      rcases a env k with h|⟨x,h,l⟩
      · rw [eval,h]; exact .inl rfl
      rcases b env k with e|⟨y,e,r⟩
      · rw [eval,h,e]; exact .inl rfl
      rw [eval,h,e]
      exact .inr ⟨_,rfl,_,_,rfl,l,r⟩
  | split _ _ a b =>
    intro k
    cases k with
    | zero => exact .inl rfl
    | succ k =>
      rcases a env k with h|⟨v,h,m⟩
      · rw [eval,h]; exact .inl rfl
      rw [Accepts] at m
      obtain ⟨_,_,rfl,l,r⟩ := m
      rw [eval,h]
      exact b ((env.push l).push r) k

theorem ready_iff {n m : Nat} (p : Plan n) (s : Plan.Images n m)
    (code : Fin n → Code)
    (em : ∀ i, p.reads i = true → emit (s i) = some (code i))
    (ok : ∀ i, p.reads i = true → Protects g (code i) (fun x => live x = true)) :
    (∃ d, Ready d g p s) ↔ ∀ i, p.reads i = true → Halts g (code i) := by
  rw [demand_iff]
  constructor
  · intro h i r
    obtain ⟨c,x,e,run,l⟩ := h i r
    rw [em i r] at e
    cases e
    exact ((success (P := fun x => live x = true)).mp ⟨x,run,l⟩).2.2
  · intro h i r
    obtain ⟨safe,post⟩ := separate.mp (ok i r)
    obtain ⟨x,run,l⟩ := success.mpr ⟨safe,post,h i r⟩
    exact ⟨_,x,em i r,run,l⟩

-- At the linking boundary, derive the safety/postcondition premise per read.
theorem checked_ready_iff {n m : Nat} (p : Plan n) (s : Plan.Images n m)
    (code : Fin n → Code) (scope : Fin n → Scope) (ty : Fin n → Ty)
    (em : ∀ i, p.reads i = true → emit (s i) = some (code i))
    (localOk : ∀ i, p.reads i = true →
      Checks (scope i) (code i) (ty i) ∧ Fits (scope i) g ∧ (ty i).on = true) :
    (∃ d, Ready d g p s) ↔ ∀ i, p.reads i = true → Halts g (code i) := by
  apply ready_iff p s code em
  intro i r k
  obtain ⟨h,env,on⟩ := localOk i r
  rcases checked h env k with e|⟨x,e,hx⟩
  · exact .inl e
  · exact .inr ⟨x,e,hx.mode.trans on⟩

end YutaRun.Guarantees
