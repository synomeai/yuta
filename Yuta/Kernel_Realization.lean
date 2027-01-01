import Yuta.Kernel_Descent
import Yuta.Kernel_Admission

/-! Computations that come with the rule they realize. -/
namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory
open YutaUsage (Fits Grant)

/-- A partial computation realizes a logical rule through its representation.
Only the optional result survives proof erasure. -/
structure Via {α β : Type} (den : β → α) (r : Rule α) where
  run : Option β
  iff_run : ∀ x, run.map den = some x ↔ r x

/-- Direct results are the identity representation. -/
abbrev Real {α : Type} (p : Rule α) := Via (id : α → α) p

namespace Via
variable {α β γ δ : Type} {den : β → α} {den' : δ → γ} {p : Rule α} {q : α → Rule γ}

def recast {r : Rule α} (a : Via den p) (h : ∀ x, p x ↔ r x) : Via den r := ⟨a.run,fun x => (a.iff_run x).trans (h x)⟩
def done {x : α} (y : β) (e : den y = x) : Via den (yields x) := ⟨some y,by simp [yields,e]⟩
def impossible (h : ∀ x, ¬ p x) : Via den p := ⟨none,by simp [h]⟩

/-- A representation can be non-injective. Only its meaning is fixed. -/
theorem some_iff {y : β} (a : Via den p) (e : a.run = some y) (x : α) :
    p x ↔ den y = x := by rw [← a.iff_run,e,Option.map_some,Option.some.injEq]

theorem none_iff (a : Via den p) : a.run = none ↔ ¬ ∃ x, p x := by
  cases e : a.run with
  | none => simp [← a.iff_run,e]
  | some y => exact iff_of_false (by simp) fun bad => bad ⟨_,(a.some_iff e _).mpr rfl⟩

/-- Pass the representation and erased evidence to the next premise.
No computation of the denotation is required by this operation. -/
@[inline] def seqWith (a : Via den p) (b : ∀ y, p (den y) → Via den' (q (den y))) :
    Via den' (thenR p q) := by
  cases e : a.run with
  | none => exact impossible fun _ ⟨x,h,_⟩ => (a.none_iff.mp e) ⟨x,h⟩
  | some y =>
    have hit := (a.some_iff e _).mpr rfl
    refine ⟨(b y hit).run,fun z => ((b y hit).iff_run z).trans
      ⟨fun h => ⟨_,hit,h⟩,fun ⟨x,h,k⟩ => ?_⟩⟩
    exact (a.some_iff e x).mp h ▸ k

def seq (a : Via den p) (b : (y : β) → (x : α) → x = den y → Via den' (q x)) :
    Via den' (thenR p q) :=
  a.seqWith fun y _ => b y (den y) rfl

@[inline] def under {c : Prop} (test : Decidable c) (b : c → Via den p) : Via den (require c p) :=
  match test with
  | .isTrue h => ⟨(b h).run,by simp [require,h,(b h).iff_run]⟩
  | .isFalse h => impossible fun _ v => h v.1

def guardR {c : Prop} (test : Decidable c) (b : Unit → Via den p) : Via den (require c p) :=
  under test fun _ => b ()

/-- Eliminate a represented result once. A failed side condition excludes
every witness, since the rule fixes its denotation. Both continuations
are specialized at the use site. -/
@[inline] def withWitness {R : Type} (a : Via den p) (test : α → Prop)
    (dec : ∀ y, Decidable (test (den y)))
    (no : (¬ ∃ x, p x ∧ test x) → R)
    (yes : ∀ y, p (den y) → test (den y) → R) : R :=
  match e : a.run with
  | none => no fun ⟨x,h,_⟩ => (a.none_iff.mp e) ⟨x,h⟩
  | some y =>
    match dec y with
    | .isTrue h => yes y ((a.some_iff e _).mpr rfl) h
    | .isFalse h => no fun ⟨x,k,t⟩ => by
      exact h ((a.some_iff e x).mp k ▸ t)

@[inline] def satisfies {test : α → Prop} (a : Via den p)
    (dec : ∀ y, Decidable (test (den y))) : Decidable (∃ x, p x ∧ test x) :=
  a.withWitness test dec .isFalse fun _ h t => .isTrue ⟨_,h,t⟩

@[inline] def existsR (a : Via den p) : Decidable (∃ x, p x) :=
  a.withWitness (fun _ => True) (fun _ => .isTrue trivial)
    (fun bad => .isFalse fun ⟨x,h⟩ => bad ⟨x,h,trivial⟩) fun _ h _ => .isTrue ⟨_,h⟩
end Via

def One {α : Type} (r : Rule α) := ∀ ⦃x y⦄, r x → r y → x = y

theorem Via.one {α β : Type} {den : β → α} {p : Rule α} (a : Via den p) : One p :=
  fun _ _ h k => Option.some.inj (((a.iff_run _).mpr h).symm.trans ((a.iff_run _).mpr k))

namespace One
variable {α β : Type} {p : Rule α} {q : α → Rule β}
theorem yields {x : α} : One (yields x) := fun _ _ a b => a.symm.trans b
theorem reject : One (reject (α := α)) := fun _ _ a => a.elim
theorem found {x : Option α} : One (found x) := fun _ _ a b => Option.some.inj (a.symm.trans b)
theorem thenR (a : One p) (b : ∀ x, One (q x)) : One (thenR p q) := fun _ _ ⟨_,x,u⟩ ⟨_,y,w⟩ => by
  cases a x y; exact b _ u w
theorem require {c : Prop} (a : One p) : One (require c p) := fun _ _ x y => a x.2 y.2

/-- An exhibited result realizes a deterministic rule. -/
@[inline] def realizeVia (one : One p) (den : β → α) (y : β) (hit : p (den y)) : Via den p :=
  (Via.done (den := den) y rfl).recast fun _ => ⟨fun e => e ▸ hit,one hit⟩

@[inline] def realize (one : One p) (x : α) (hit : p x) : Real p :=
  one.realizeVia id x hit

/-- A deterministic premise with a known witness needs no second decision.
This equality holds for every continuation, including rejection. -/
theorem bind_eq (one : One p) {x} (hit : p x) (next : α → Rule β) :
    (p >>>= next) = next x := by
  funext y
  exact propext ⟨fun ⟨_,h,z⟩ => one h hit ▸ z,fun z => ⟨x,hit,z⟩⟩

end One

/-- Logical representability, not a procedure for choosing a witness.
Only the reverse implication uses classical case analysis. -/
theorem Via.nonempty_iff {α β : Type} (den : β → α) (p : Rule α) :
    Nonempty (Via den p) ↔ One p ∧ ∀ x, p x → ∃ y, den y = x := by
  constructor
  · rintro ⟨a⟩
    exact ⟨a.one,fun x h => by
      obtain ⟨y,_,e⟩ := Option.map_eq_some_iff.mp ((a.iff_run x).mpr h)
      exact ⟨y,e⟩⟩
  · rintro ⟨one,repr⟩
    by_cases h : ∃ x, p x
    · obtain ⟨x,hx⟩ := h
      obtain ⟨y,rfl⟩ := repr x hx
      exact ⟨one.realizeVia den y hx⟩
    · exact ⟨Via.impossible fun x hx => h ⟨x,hx⟩⟩

theorem Real.nonempty_iff {α : Type} (p : Rule α) : Nonempty (Real p) ↔ One p :=
  (Via.nonempty_iff id p).trans (and_iff_left fun x _ => ⟨x,rfl⟩)

theorem thenSome {α β : Type} (a : α) (q : α → Rule β) :
    (found (some a) >>>= q) = q a := One.found.bind_eq rfl q

namespace Real
variable {α β : Type} {p : Rule α} {q : α → Rule β}
export Via (impossible guardR under satisfies existsR)

def done (x : α) : Real (yields x) := Via.done x rfl
def lookup (x : Option α) : Real (found x) := ⟨x,fun _ => by rw [Option.map_id]; rfl⟩
def fail : Real (reject (α := α)) := impossible fun _ => id

@[inline] def seqWith (a : Real p) (b : ∀ x, p x → Real (q x)) : Real (thenR p q) :=
  Via.seqWith a b

def seq (a : Real p) (b : ∀ x, Real (q x)) : Real (thenR p q) :=
  seqWith a fun x _ => b x

def piR {p' : Rule Expr} (a : Real p') {f : Grant → Rule Uses} (b : ∀ x, Real (f x)) :
    Real (viaPi p' f) := by
  unfold viaPi
  refine seq a ?_
  intro x
  cases x <;> first | exact fail | exact b _

def pairR {p' : Rule Expr} (a : Real p') {f : Grant → Grant → Expr → Expr → Rule Uses}
    (b : ∀ x y s t, Real (f x y s t)) : Real (viaPair p' f) := by
  unfold viaPair
  refine seq a ?_
  intro x
  cases x <;> first | exact fail | exact b _ _ _ _

end Real

def budgetR (frame : Ctx) (u : Uses) : Decidable (InBudget frame u) := by
  unfold InBudget
  infer_instance

end Yuta.Decision.Total

namespace Yuta.Admission.WalkWith
open Yuta.Term Yuta.Decision.Total
variable {I : Type} {M : I → Sort v} {S : I} {A : {R : I} → M R → Expr → Type u}
  (node : ∀ {R} (m : M R) (t : Expr), Requests (M := M) (@A) t → A m t)
variable {α β : Type} {den : β → α} {p : Rule α}

/-- Any executable projection induces its own judgment. No witness,
uniqueness or decision procedure for the projection is assumed. -/
@[inline] def descend.realize (m : M S) (t : Expr) (read : A m t → Option β) (den : β → α) :
    Via den (fun x => descend.Derives (A := @A) (@node) m t
      (fun v => (read v).map den = some x)) :=
  ⟨read (descend (A := @A) (@node) m t),fun x => (descend.derives_iff (A := @A) (@node) m t (fun v => (read v).map den = some x)).symm⟩

/-- A certified projection identifies the induced judgment with an
independently stated rule. The representation need not be injective. -/
theorem descend.correct (m : M S) (t : Expr) (read : A m t → Via den p) (x : α) :
    descend.Derives (A := @A) (@node) m t (fun v => (read v).run.map den = some x) ↔ p x :=
  (descend.derives_iff (A := @A) (@node) m t _).trans ((read _).iff_run x)

end Yuta.Admission.WalkWith
