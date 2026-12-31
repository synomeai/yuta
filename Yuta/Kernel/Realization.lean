import Yuta.Kernel.Admission

/-! Computations that come with the rule they realize. -/
namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory
open YutaUsage (Fits Mode)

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

/-- Pass the representation and erased evidence to the next premise.
No computation of the denotation is required by this operation. -/
@[inline] def seqWith (a : Via den p) (b : ∀ y, p (den y) → Via den' (q (den y))) :
    Via den' (thenR p q) := by
  cases e : a.run with
  | none => exact impossible fun _ ⟨x,h,_⟩ => by rw [← a.iff_run,e] at h; cases h
  | some y =>
    have hit : p (den y) := (a.iff_run _).mp (by rw [e]; rfl)
    refine ⟨(b y hit).run,fun z => ((b y hit).iff_run z).trans
      ⟨fun h => ⟨_,hit,h⟩,fun ⟨x,h,k⟩ => ?_⟩⟩
    have := (a.iff_run x).mpr h
    rw [e] at this; cases this; exact k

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
  | none => no fun ⟨x,h,_⟩ => by rw [← a.iff_run,e] at h; cases h
  | some y =>
    match dec y with
    | .isTrue h => yes y ((a.iff_run _).mp (by rw [e]; rfl)) h
    | .isFalse h => no fun ⟨x,k,t⟩ => by
      rw [← a.iff_run,e] at k; cases k; exact h t

@[inline] def satisfies {test : α → Prop} (a : Via den p)
    (dec : ∀ y, Decidable (test (den y))) : Decidable (∃ x, p x ∧ test x) :=
  a.withWitness test dec .isFalse fun _ h t => .isTrue ⟨_,h,t⟩

@[inline] def existsR (a : Via den p) : Decidable (∃ x, p x) :=
  a.withWitness (fun _ => True) (fun _ => .isTrue trivial)
    (fun bad => .isFalse fun ⟨x,h⟩ => bad ⟨x,h,trivial⟩) fun _ h _ => .isTrue ⟨_,h⟩
end Via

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

def piR {p' : Rule Expr} (a : Real p') {f : Mode → Rule Uses} (b : ∀ x, Real (f x)) :
    Real (viaPi p' f) := by
  unfold viaPi
  refine seq a ?_
  intro x
  cases x <;> first | exact fail | exact b _

def pairR {p' : Rule Expr} (a : Real p') {f : Mode → Mode → Expr → Expr → Rule Uses}
    (b : ∀ x y s t, Real (f x y s t)) : Real (viaPair p' f) := by
  unfold viaPair
  refine seq a ?_
  intro x
  cases x <;> first | exact fail | exact b _ _ _ _

/-- The one pair type that a head can have is known already. -/
def atPair {p' : Rule Expr} {q : Mode → Mode → Expr → Expr → Rule Uses} {b c a e}
    (hit : p' (.sigma b c a e)) (only : ∀ n, p' n → .sigma b c a e = n) (r : Real (q b c a e)) :
    Real (viaPair p' q) := ⟨r.run,fun u => (r.iff_run u).trans
  ⟨fun h => ⟨_,hit,h⟩,fun ⟨n,k,h⟩ => by cases only n k; exact h⟩⟩

end Real

-- Only evaluate the continuation after proving its prerequisites.
def both {P Q : Prop} (p : Decidable P) (q : P → Decidable Q) : Decidable (P ∧ Q) := by
  cases p with
  | isFalse bad => exact .isFalse fun h => bad h.1
  | isTrue h =>
    cases q h with
    | isFalse bad => exact .isFalse fun a => bad a.2
    | isTrue b => exact .isTrue ⟨h,b⟩

def budgetR (frame : Ctx) (u : Uses) : Decidable (InBudget frame u) := by
  unfold InBudget
  infer_instance

def allR {α : Type} {P : α → Prop} (test : ∀ a, Decidable (P a)) :
    (xs : List α) → Decidable (∀ a ∈ xs, P a)
  | [] => .isTrue (by simp)
  | a::xs => by
    rw [List.forall_mem_cons]
    exact both (test a) fun _ => allR test xs

end Yuta.Decision.Total
