import K2

namespace Yuta.K2.Conv.Strategy
open Mixed K1
variable {n m : Nat}

def runtime (d : D) := d.get 1

theorem hom : runtime 0 = 0 ∧ runtime 1 = 1 ∧
    (∀ a b, runtime (a+b) = runtime a + runtime b) ∧
    (∀ a b, runtime (a*b) = runtime a * runtime b) :=
  ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem projected (M : Mat D m n) (v : Demand n) :
    runtime ∘ act M v = act (fun i j => runtime (M i j)) (runtime ∘ v) :=
  channel M v 1

theorem kernel (d : D) : runtime d = 0 ↔
    d = 0 ∨ d = lo .erased ∨ d = hi .ghostReuse := by
  constructor
  · intro h
    unfold runtime at h
    have eq : d = pair (d.get 0) 0 (Nat.zero_le _) := by
      apply Grade.ext
      intro i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · rfl
      · exact h
    rw [eq]
    cases d.get 0 with
    | none => left; apply Grade.ext; intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
    | once => exact .inr (.inl rfl)
    | many => exact .inr (.inr rfl)
  · rintro (rfl|rfl|rfl) <;> rfl

theorem zeroSum (a b : D) : runtime (a+b) = 0 ↔ runtime a = 0 ∧ runtime b = 0 := by
  change runtime a + runtime b = 0 ↔ _
  cases runtime a <;> cases runtime b <;> decide

theorem zeroProduct (a b : D) : runtime (a*b) = 0 ↔ runtime a = 0 ∨ runtime b = 0 := by
  change runtime a * runtime b = 0 ↔ _
  cases runtime a <;> cases runtime b <;> decide

-- A typed front end resolves application modes. No executable policy here.
inductive Tree : Nat → Type where
  | missing : Tree k
  | ty : Tree k
  | var : Fin k → Tree k
  | bind : Calls → Mode → Tree (k+1) → Tree k
  | app : Mode → Tree k → Tree k → Tree k

def mark (fuel : Nat) {n : Nat} (g : Ctx n) : Term n → Tree n
  | .univ _ | .pi .. => .ty
  | .var i => .var i
  | .lam k b a t => .bind k b (mark fuel (.bind g b a) t)
  | .app f x =>
    match infer fuel g f with
    | some F =>
      match reduce fuel F with
      | .pi _ b _ _ => .app b (mark fuel g f) (mark fuel g x)
      | _ => .missing
    | none => .missing

-- No types, inference, conversion, evaluator or fuel in this pass.
def audit {n : Nat} (G : Env n) : Tree n → Option (Demand n × Plan n)
  | .missing => none
  | .ty => some (fun _ => 0,.typeOnly)
  | .var i => some (basis i,.var i)
  | .bind k b t =>
    match audit (extendEnv b G) t with
    | none => none
    | some (v,p) =>
      if Within b (v 0) ∧ (k = .many → Dup G (outer v)) then
        some (outer v,.bind (live b) p)
      else none
  | .app b f x =>
    match audit G f, audit G x with
    | some (u,p), some (v,q) => some (combine b u v,applyPlan b p q)
    | _, _ => none

theorem splitScan (fuel : Nat) (g : Ctx n) (t : Term n) :
    audit (modes g) (mark fuel g t) = scan fuel g t := by
  induction t with
  | univ | pi | var => rfl
  | lam k b a t _ ih =>
    rw [mark,audit,scan,← ih,modes]
    cases audit (extendEnv b (modes g)) (mark fuel (.bind g b a) t) <;> rfl
  | app f x l r =>
    rw [mark,scan]
    cases infer fuel g f with
    | none => rfl
    | some F =>
      cases hf : scan fuel g f <;> cases hx : scan fuel g x <;> cases e : reduce fuel F <;> simp [audit,l,r,hf,hx,e]

def separate (fuel : Nat) (g : Ctx n) (t : Term n) : Option (Term n × Plan n) := do
  guard (formed fuel g)
  let A ← infer fuel g t
  let (v,p) ← audit (modes g) (mark fuel g t)
  guard (OK (modes g) v)
  return (A,p)

theorem splitCheck (fuel : Nat) (g : Ctx n) (t : Term n) :
    separate fuel g t = Conv.check fuel g t := by
  unfold separate Conv.check
  rw [splitScan]

inductive Policy where | name | value

-- Target has only lambdas. Use a closed identity for the dummy value.
-- The added formal parameter is unreachable on a checked retained path.
def lower (s : Policy) {n : Nat} : Tree n → Plan n
  | .missing | .ty => .typeOnly
  | .var i => .var i
  | .bind _ b t => .bind (match s with | .name => live b | .value => true) (lower s t)
  | .app b f x =>
    match s with
    | .name => applyPlan b (lower s f) (lower s x)
    | .value => .app (lower s f) (if live b then lower s x else .bind true (.var 0))

theorem oldPlan {G : Env n} {t : Tree n} {d : Demand n} {p : Plan n}
    (h : audit G t = some (d,p)) : lower .name t = p := by
  induction t with
  | missing => contradiction
  | ty | var => cases h; rfl
  | bind _ _ _ ih =>
    rw [audit] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h; rw [lower,ih ‹_›]
  | app _ _ _ a x =>
    rw [audit] at h
    split at h <;> try contradiction
    cases h; rw [lower,a ‹_›,x ‹_›]

theorem prepare {g : Ctx n} {t A : Term n} {p : Plan n}
    (h : Conv.check fuel g t = some (A,p)) :
    lower .name (mark fuel g t) = p := by
  rw [← splitCheck] at h
  unfold separate at h
  cases ha : infer fuel g t <;> cases hv : audit (modes g) (mark fuel g t) <;>
    simp [ha,hv,guard] at h
  split at h <;> try contradiction
  simp at h
  split at h <;> try contradiction
  cases h
  exact oldPlan hv

-- Both backends consume a single checked tree. The old projection's
-- typeOnly policy is kept, unlike the paper's universe placeholder.
def generate (s : Policy) (fuel : Nat) (g : Ctx n) (t : Term n) : Option (Code (width g)) := do
  let _ ← separate fuel g t
  emit (layout g) (lower s (mark fuel g t))

theorem sameName (fuel : Nat) (g : Ctx n) (t : Term n) :
    generate .name fuel g t = compile fuel g t := by
  unfold generate compile
  rw [splitCheck]
  cases h : Conv.check fuel g t with
  | none => rfl
  | some z => obtain ⟨_,_⟩ := z; rw [prepare h]; rfl

-- Call by value on closed target code. Only lambdas are values.
def strictStep {n : Nat} : Code n → Option (Code n)
  | .var _ => none
  | .lam _ => none
  | .app (.lam b) (.lam x) => some (b.replace (Fin.cases (.lam x) Code.var))
  | .app (.lam b) x => (strictStep x).map (.app (.lam b))
  | .app f x => (strictStep f).map (fun g => .app g x)

def strictRun : Nat → Code 0 → Option (Code 0)
  | 0, t => if (strictStep t).isNone then some t else none
  | f+1, t => match strictStep t with
    | none => some t
    | some s => strictRun f s

theorem waits {b : Mode} {a : Term 0} {t : Term 1} {c : Code 0}
    (h : generate .value fuel .nil (.lam k b a t) = some c) :
    strictStep c = none := by
  unfold generate at h
  cases e : separate fuel .nil (.lam k b a t) <;> simp [e,mark,lower,emit] at h
  cases z : emit (keep (layout Ctx.nil)) (lower .value (mark fuel (.bind .nil b a) t)) <;> simp [z] at h
  cases h
  exact (show ∀ b : Code 1, strictStep (.lam b) = none from by intro b; simp [strictStep]) _


-- Success of the old projection implies success of the strict projection.
-- Only availability of slots is needed; their packed indices may differ.
theorem strictExists {l : Nat} (t : Tree n) {ρ : Layout n m} {τ : Layout n l}
    (avail : ∀ i, (ρ i).isSome = true → (τ i).isSome = true)
    {c : Code m} (h : emit ρ (lower .name t) = some c) :
    ∃ z, emit τ (lower .value t) = some z := by
  induction t generalizing m l with
  | ty | missing => contradiction
  | var i =>
    obtain ⟨_,a,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_,z⟩ := Option.isSome_iff_exists.mp (avail i (by simp [a]))
    simp [lower,emit,z]
  | bind _ b t ih =>
    cases hb : live b with
    | true =>
      simp only [lower,hb,emit,Option.map_eq_some_iff] at h
      obtain ⟨_,e,_⟩ := h
      have w : ∀ i, (keep ρ i).isSome = true → (keep τ i).isSome = true := by
        intro i
        cases i using Fin.cases with
        | zero => exact fun _ => rfl
        | succ i => simpa [keep] using avail i
      obtain ⟨_,f⟩ := ih w e
      simp [lower,emit,f]
    | false =>
      simp only [lower,hb,emit] at h
      have w : ∀ i, (drop ρ i).isSome = true → (keep τ i).isSome = true := by
        intro i
        cases i using Fin.cases with
        | zero => exact fun _ => rfl
        | succ i => simpa [drop,keep] using avail i
      obtain ⟨_,f⟩ := ih w h
      simp [lower,emit,f]
  | app b f x a z =>
    cases hb : live b with
    | false =>
      simp only [lower,applyPlan,hb,Bool.false_eq_true,ite_false] at h
      obtain ⟨_,g⟩ := a avail h
      simp [lower,emit,hb,g,keep]
    | true =>
      simp only [lower,applyPlan,hb,ite_true] at h
      obtain ⟨_,e,_,u,_⟩ := appParts h
      obtain ⟨_,g⟩ := a avail e
      obtain ⟨_,j⟩ := z avail u
      simp [lower,emit,hb,g,j]

theorem both {g : Ctx n} {t : Term n} {c : Code (width g)}
    (h : compile fuel g t = some c) : ∃ z, generate .value fuel g t = some z := by
  rw [← sameName] at h
  unfold generate at *
  cases e : separate fuel g t with
  | none => simp [e] at h
  | some a =>
    rw [e] at h
    exact strictExists (mark fuel g t) (ρ := layout g) (τ := layout g) (fun _ p => p) h


-- A source slot has no retained occurrence in either generated plan.
def Absent {n : Nat} : Plan n → Fin n → Prop
  | .typeOnly, _ => True
  | .var j, i => i ≠ j
  | .bind _ p, i => Absent p i.succ
  | .app p q, i => Absent p i ∧ Absent q i

theorem support {G : Env n} {t : Tree n} {d : Demand n} {p : Plan n}
    (h : audit G t = some (d,p)) (s : Policy) (i : Fin n) :
    runtime (d i) = 0 ↔ Absent (lower s t) i := by
  induction t with
  | missing => contradiction
  | ty => cases h; exact iff_of_true rfl True.intro
  | var j =>
    cases h
    by_cases z : i = j
    · subst i; simp [basis,lower,Absent]; decide
    · simp [basis,z,lower,Absent]; rfl
  | bind _ _ _ ih =>
    rw [audit] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h; exact ih ‹_› i.succ
  | app b _ _ l r =>
    rw [audit] at h
    split at h <;> try contradiction
    rename_i u a v q f x
    cases h
    simp only [combine,zeroSum,zeroProduct,l f,r x]
    have z : runtime (hi b) = 0 ↔ live b = false := by cases b <;> decide
    cases s <;> cases hb : live b <;> simp [z,hb,lower,applyPlan,Absent,Fin.succ_ne_zero]

theorem dummyUnused {G : Env n} {t : Tree (n+1)} {d : Demand n} {p : Plan n}
    (h : audit G (.bind k b t) = some (d,p)) (ghost : live b = false) :
    Absent (lower .value t) 0 := by
  rw [audit] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i v q body ok
  apply (support body .value 0).mp
  have a := (ok.1 1).2
  unfold runtime
  generalize (v 0).get 1 = x at *
  cases b <;> cases x <;> first | rfl | contradiction

end Yuta.K2.Conv.Strategy
