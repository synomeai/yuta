import research.Sharing
import research.Index
import research.Dependency

/-! R4-H2. Capability evidence for formed types, not new typing rules. -/
namespace Yuta.Pilot.R4H2
open Expr RawEq Examples Sharing

variable {g h : Ctx} {A B X F : Expr} {σ : Sub} {b : Binder} {u : Universe}
abbrev EqTy := Conv true
abbrev NatArg (g : Ctx) (x : Expr) := R4.Deriv g x n []

-- Provider classifies signatures. It never grants the requested result.
inductive Provider (runtime : Bool) : Expr → Prop where
  | type : Provider runtime (.sort (.type i))
  | prop : runtime = false → Provider runtime (.sort .prop)
  | fn : Provider runtime t → Provider runtime (.pi k p a t)
  | move : Provider runtime a → EqTy a z → Provider runtime z

theorem Provider.sub (p : Provider r A) (σ : Sub) : Provider r (subst σ A) := by
  induction p generalizing σ with
  | type => exact .type
  | prop e => exact .prop e
  | fn _ ih => exact .fn (ih _)
  | move _ e ih => exact .move (ih σ) (e.sub σ)

theorem Provider.noProp (p : Provider true A) : ¬ EqTy A (.sort .prop) := by
  induction p with
  | type => intro e; have := e.sorts; contradiction
  | prop h => contradiction
  | fn =>
    intro e
    have := e.keys (K := .pi _ _) (L := .sort _) rfl rfl
    contradiction
  | move _ e ih => exact fun q => ih (e.trans q)

-- A concrete runtime result ends in Nat or a formed Sigma.
-- This fragment does not infer representation through abstract Pi tails.
inductive Concrete : Expr → Prop where
  | nat : Concrete n
  | sigma : Concrete (.sigma l r a t)
  | fn : Concrete t → Concrete (.pi k p a t)

theorem Concrete.sub (p : Concrete A) (σ : Sub) : Concrete (subst σ A) := by
  induction p generalizing σ with
  | nat => exact .nat
  | sigma => exact .sigma
  | fn _ ih => exact .fn (ih _)

def published (g : Ctx) (i : Nat) : Requirement :=
  (g[i]?.map fun p => p.1.requires).getD {}

-- Distinguish a bare type from a saturated unary family by its signature.
inductive Use (g : Ctx) : Nat → Expr → Prop where
  | bare : Slot g i p U → Use g i (.var i)
  | family : Slot g i p Index.familyTy → NatArg g x → Use g i (.app (.var i) x)

inductive Value (g : Ctx) : Expr → Prop where
  | concrete : Concrete a → Value g a
  | abstractAt : Use g i a → (published g i).value = true → Value g a
  | move : Value g a → EqTy a z → Value g z

-- Limit the Share substitution test to known heads and typed uses.
inductive Covered (g : Ctx) : Expr → Prop where
  | rigid : key a = some k → (∀ i j, k ≠ .param i j) → Covered g a
  | use : Use g i a → Covered g a
  | move : Covered g a → EqTy a z → Covered g z

structure Allowed (g : Ctx) (p : Binder) (a : Expr) (level : Universe) : Prop where
  basic : p.requires = {} ∨ (p.phase = .erase ∧ Provider p.requires.value a)
  copy : p.usage = .unrestricted → Share g a
  repr : p.phase = .exist → level ≠ .prop ∧ Value g a

theorem Allowed.move (q : Allowed g b A u) (e : EqTy A B) : Allowed g b B u := by
  refine ⟨?_,fun w => (q.copy w).move e,fun w => ⟨(q.repr w).1,(q.repr w).2.move e⟩⟩
  exact q.basic.imp_right fun z => ⟨z.1,z.2.move e⟩

theorem invariant (e : EqTy A B) : Allowed g b A u ↔ Allowed g b B u :=
  ⟨fun p => p.move e,fun p => p.move e.symm⟩

structure Result (g : Ctx) (r : Requirement) (a : Expr) : Prop where
  repr : r.value = true → Value g a
  copy : r.share = true → Share g a

def Family (g : Ctx) (r : Requirement) (f : Expr) :=
  ∀ (extra : Ctx) x, NatArg (extra ++ g) x →
    Result (extra ++ g) r (.app (rename (fun i => i + extra.length) f) x)

theorem now (q : Family g r F) (x : Expr) (hx : NatArg g x) : Result g r (.app F x) := by
  have w : Result g r (.app (rename id F) x) := q [] x hx
  rwa [rename_id] at w

theorem Result.move (q : Result g r A) (e : EqTy A B) : Result g r B :=
  ⟨fun w => (q.repr w).move e,fun w => (q.copy w).move e⟩

theorem family_move (q : Family g r F) (e : EqTy F B) : Family g r B :=
  fun ext x hx => (q ext x hx).move (.app (e.ren _) (.refl _))

-- Separate preservation of pure indices from capability obligations.
structure Supply (g h : Ctx) (σ : Sub) : Prop where
  indices : ∀ x, NatArg g x → NatArg h (subst σ x)
  bare : ∀ {i p}, Slot g i p U → Result h (published g i) (σ i)
  family : ∀ {i p}, Slot g i p Index.familyTy → Family h (published g i) (σ i)

theorem mapIndices (s : R4.Images g h σ m) (x : Expr) (hx : NatArg g x) :
    NatArg h (subst σ x) := hx.sub s

theorem Supply.atUse (s : Supply g h σ) (a : Use g i A) :
    Result h (published g i) (subst σ A) := by
  cases a with
  | bare p => exact s.bare p
  | family p q => exact now (s.family p) _ (s.indices _ q)

theorem Value.sub (q : Value g A) (s : Supply g h σ) : Value h (subst σ A) := by
  induction q with
  | concrete c => exact .concrete (c.sub σ)
  | abstractAt a e => exact (s.atUse a).repr e
  | move _ e ih => exact ih.move (e.sub σ)

theorem publishedShare (a : Use g i A) : Share g A ↔ (published g i).share = true := by
  cases a with
  | bare =>
    rw [visible (K := .param _ 0) rfl]
    simp only [permits,published]; cases g[i]? <;> rfl
  | family =>
    rw [visible (K := .param _ 1) rfl]
    simp only [permits,published]; cases g[i]? <;> rfl

theorem share_sub (a : Covered g A) (s : Supply g h σ) (q : Share g A) :
    Share h (subst σ A) := by
  induction a with
  | use w => exact (s.atUse w).copy ((publishedShare w).mp q)
  | move _ e ih => exact (ih (q.move e.symm)).move (e.sub σ)
  | rigid hk no =>
    apply Sharing.substOfSupply σ q
    intro y i arity py ky _
    exact False.elim (no i arity (Option.some.inj ((py.keyStable hk).symm.trans ky)))

theorem Allowed.sub (q : Allowed g b A u) (a : Covered g A) (s : Supply g h σ) :
    Allowed h b (subst σ A) u := by
  refine ⟨?_,fun w => share_sub a s (q.copy w),fun w => ⟨(q.repr w).1,(q.repr w).2.sub s⟩⟩
  exact q.basic.imp_right fun z => ⟨z.1,z.2.sub σ⟩

-- A private representation cannot leak through a chain of conversions.
theorem valueAtFamily (q : Value g A) (e : EqTy A (.app (.var i) X)) :
    (published g i).value = true := by
  induction q with
  | concrete c =>
    cases c with
    | nat => have := e.keys (K := .name "Nat" 0) (L := .param i 1) rfl rfl; contradiction
    | sigma => have := e.keys (K := .sigma _ _) (L := .param i 1) rfl rfl; contradiction
    | fn => have := e.keys (K := .pi _ _) (L := .param i 1) rfl rfl; contradiction
  | abstractAt w ok =>
    cases w with
    | bare => have := e.keys (K := .param _ 0) (L := .param i 1) rfl rfl; cases this
    | family => exact e.atVar.1 ▸ ok
  | move _ eq ih => exact ih (eq.trans e)

end Yuta.Pilot.R4H2

namespace Yuta.K1b.Views

-- Permission to mention a public description, not to inspect a payload.
-- This policy is on the source syntax, before reduction.
variable {n m : Nat}
abbrev Policy (n : Nat) := Fin n → Bool

def Public (P : Policy n) : Ix n → Prop
  | .unit => True
  | .var i => P i = true
  | .pair x y => Public P x ∧ Public P y

def Scoped (P : Policy n) : Ty n → Prop
  | .receipt x => Public P x
  | .app _ x => Public P x

theorem replace {P : Policy n} {Q : Policy m} {σ : Fin n → Ix m}
    (ok : ∀ i, P i = true → Public Q (σ i)) (x : Ix n) :
    Public P x → Public Q (inst σ x) := by
  induction x with
  | unit => exact id
  | var i => exact ok i
  | pair _ _ l r => exact fun h => ⟨l h.1,r h.2⟩

theorem subst {P : Policy n} {Q : Policy m} {σ : Fin n → Ix m}
    (ok : ∀ i, P i = true → Public Q (σ i)) (A : Ty n) :
    Scoped P A → Scoped Q (reindex σ A) := by
  cases A <;> exact replace ok _

theorem reduce {P : Policy n} (A : Ty n) : Scoped P A → Public P (index A) := by
  cases A with
  | receipt => exact id
  | app f x =>
    intro h
    have all (a : Ix 1) : Public (fun _ => true) a := by
      induction a <;> simp_all [Public]
    exact replace (P := fun _ => true) (σ := fun _ => x) (fun _ _ => h) f (all f)

-- The converse fails. A constant template erases its private argument.
theorem privateRedex :
    ∃ A B : Ty 1, index A = index B ∧ Scoped (fun _ => false) B ∧
      ¬ Scoped (fun _ => false) A :=
  ⟨.app .unit (.var 0),.receipt .unit,rfl,True.intro,by intro h; contradiction⟩

end Yuta.K1b.Views
