import Tests.Boundaries

/-! H13 and H15. Experiments on type expressions. No untrusted input
    may be accepted solely because a raw reduct looks well-formed. -/
namespace Tests.TypeView
open Yuta Yuta.Expr Yuta.Check Tests.Sigma Tests.Boundaries

-- Only beta at the head of an application spine. No delta, eta or let.
def whnf : Nat → Expr → Option Expr
  | 0, _ => none
  | n+1, .app f x => do
    let h ← whnf n f
    match h with
    | .lam _ _ body => whnf n (instantiate body x)
    | _ => some (.app h x)
  | _+1, t => some t

-- Inspect Pi codomains as well: checking only the outermost constructor
-- misses functions returning a hidden sort. Domains are observed separately.
def view : Nat → Expr → Option Expr
  | 0, _ => none
  | n+1, t => do
    let h ← whnf (n+1) t
    match h with
    | .pi k b a r => return .pi k b a (← view n r)
    | _ => some h

-- Check an open type under i : Nat before observing it. A linear erased
-- binder permits either data or sorts without requiring reusability.
inductive Outcome where
  | badSource
  | exhausted
  | verdict (err : Option Yuta.Check.Error)
  deriving Repr, DecidableEq

def test (observe : Nat → Expr → Option Expr) (n : Nat) (b : Binder) (a : Expr) : Outcome :=
  match formation (arr ghost natTy (arr token a natTy)) with
  | .error .depthLimit => .exhausted
  | .error _ => .badSource
  | .ok _ =>
    match observe n a with
    | none => .exhausted
    | some h =>
      match formation (arr ghost natTy (arr b h natTy)) with
      | .error .depthLimit => .exhausted
      | r => .verdict (result r)

#guard test view 8 live redexTy == .verdict none
#guard test view 8 live redexTy == test view 8 live natTy
#guard test view 8 lin hiddenType == .verdict (some .phase)
#guard test view 8 lin hiddenType == test view 8 lin exposedType
#guard test view 8 ghost hiddenType == .verdict none
#guard test view 1 live redexTy == .exhausted

-- H13 counterexample: inspecting the outer Pi only.
def inner := arr ghost natTy hiddenType
def innerExposed := arr ghost natTy exposedType
#guard test whnf 8 lin inner == .verdict none
#guard test whnf 8 lin innerExposed == .verdict (some .phase)
#guard test view 8 lin inner == .verdict (some .phase)
#guard test view 8 lin inner == test view 8 lin innerExposed

-- A discarded ill-typed argument must not become a valid type by reduction.
def bad := app fixed (.sort (.type 0))
#guard whnf 8 bad == some natTy
#guard test view 8 live bad == .badSource

-- A top-level preprocessing pass is also insufficient: the old checker
-- can reject a domain inside a Pi before the pass starts. The shared view
-- must be called *during* binder formation.
def nested := arr live redexTy natTy
#guard test view 8 lin nested == .badSource
#guard test view 8 lin (arr live natTy natTy) == .verdict none

-- Do not compute under opaque heads or inside a Sigma unnecessarily.
#guard whnf 8 (app (.var 1) redexTy) == some (app (.var 1) redexTy)
#guard whnf 8 (sigma live lin natTy redexTy) == some (sigma live lin natTy redexTy)

-- H15. Independently of the algorithm, what must a future type equality
-- preserve? Relate views with congruent Pi/Sigma and arbitrary *neutral*
-- leaves. A leaf equality must be justified by a separate conversion rule.
-- This is a necessary interface invariant, NOT a type equality checker.
inductive Neutral : Expr → Prop where
  | var : Neutral (.var i)
  | app : Neutral f → Neutral (.app f x)

inductive Aligned : Expr → Expr → Prop where
  | same : Aligned a a
  | neutral : Neutral x → Neutral y → Aligned x y
  | pi : Aligned a a' → Aligned t t' →
      Aligned (.pi k b a t) (.pi k b a' t')
  | sigma : Aligned a a' → Aligned t t' →
      Aligned (.sigma b s a t) (.sigma b s a' t')

open Yuta.Typing

private theorem neutral_opaque {x} (h : Neutral x) :
    ¬ Family x ∧ ¬ Reusable x := by
  cases h <;> constructor
  all_goals intro h; cases h

theorem aligned_policy {a b} (h : Aligned a b) :
    (Family a ↔ Family b) ∧ (Reusable a ↔ Reusable b) := by
  induction h with
  | same => exact ⟨Iff.rfl, Iff.rfl⟩
  | neutral hx hy =>
    obtain ⟨f, r⟩ := neutral_opaque hx
    obtain ⟨g, s⟩ := neutral_opaque hy
    simp [f, r, g, s]
  | pi _ _ _ ht =>
    refine ⟨ht.1, ?_⟩
    constructor <;> intro h <;> cases h <;> exact .fn
  | sigma =>
    refine ⟨Iff.rfl, ?_⟩
    constructor <;> intro h <;> cases h <;> exact .both (by assumption) (by assumption)

theorem aligned_binder {a b} (h : Aligned a b) (param : Binder) (u : Universe) :
    Admits param a u ↔ Admits param b u := by
  simp only [Admits, (aligned_policy h).1, (aligned_policy h).2]

theorem aligned_argument {a b} (h : Aligned a b) (p q : Position) (param : Binder) :
    Argument p param a q ↔ Argument p param b q := by
  simp only [Argument, (aligned_policy h).1]

-- Exercise the old binder checker after exposing the relevant constructors.
-- The expression a is closed, so wrapping it does not capture the new i.
def samples := [natTy, exposedType, arr live natTy natTy, pi .linear live natTy natTy,
  sigma live live natTy natTy, sigma live lin natTy natTy,
  sigma live token natTy natTy, arr ghost natTy exposedType, propId]
def hide (t : Expr) := app (lam ghost natTy t) (.var 0)
#guard samples.all fun a =>
  let delayed := hide (hide a)
  [live, ghost, lin, token].all fun b =>
    let expected := test view 12 b a
    (expected matches .verdict _) &&
      test view 12 b (hide a) == expected && test view 12 b delayed == expected
-- Current checks give the same verdict for many and once when used
-- linearly. Equality must still retain the call count.
example : ¬ Aligned (arr live natTy natTy) (pi .linear live natTy natTy) := by
  intro h
  cases h with
  | neutral h _ => cases h
example : ¬ Aligned (sigma live lin natTy natTy) (sigma live token natTy natTy) := by
  intro h
  cases h with
  | neutral h _ => cases h

end Tests.TypeView
