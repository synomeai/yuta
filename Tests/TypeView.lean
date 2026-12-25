import Tests.Boundaries

/-! M0-H13 and M0-H15. Experiments on type expressions. No untrusted input
    may be accepted solely because a raw reduct looks well-formed. -/
namespace Tests.TypeView
open Yuta Yuta.Expr Yuta.Check Tests.Sigma Tests.Boundaries

open Yuta.TypeView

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

-- M0-H13 counterexample: inspecting the outer Pi only.
def inner := arr ghost natTy hiddenType
def innerExposed := arr ghost natTy exposedType
#guard whnf 8 inner == some inner
#guard view 8 inner == some innerExposed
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
#guard test view 8 lin nested == .verdict none
#guard test view 8 lin (arr live natTy natTy) == .verdict none

-- Exercise the kernel directly without first rewriting the input in a test.
#guard result (formation (arr ghost natTy (arr lin inner natTy))) == some .phase
#guard result (formation (arr ghost natTy nested)) == none
#guard result (formation (arr live bad natTy)) == some .mismatch
#guard result (formation (sigma ghost live natTy redexTy)) == none
#guard result (formation (sigma ghost lin natTy hiddenType)) == some .phase

-- A hidden sort in a parameter routes its argument to index position.
-- An erased linear variable cannot be consumed there, even in a proof.
def hidden := app (lam ghost (.sort (.type 0)) exposedType) natTy
def applyHidden := lam token hidden
  (app (lam token hidden (.var 0)) (.var 0))
#guard result (check .proof applyHidden (arr token hidden hidden)) == some .linearAccess
def packHidden := sigma ghost token (.sort (.type 0)) hidden
#guard result (check .proof (lam token hidden (pair packHidden natTy (.var 0)))
  (arr token hidden packHidden)) == some .linearAccess
#guard result (check .run (.const "unknown") hidden) == some .phase
#guard result (check .proof (.const "unknown") hidden) == some .unknown

-- Observation does not introduce general conversion.
def aliasNat := app (lam ghost (.sort (.type 0)) natTy) natTy
#guard result (check .run (lam live natTy (.var 0)) (arr live aliasNat aliasNat)) == some .mismatch

-- Do not compute under opaque heads or inside a Sigma unnecessarily.
#guard whnf 8 (app (.var 1) redexTy) == some (app (.var 1) redexTy)
#guard whnf 8 (sigma live lin natTy redexTy) == some (sigma live lin natTy redexTy)

-- M0-H15. Independently of the algorithm, what must a future type equality
-- preserve? Relate views with congruent Pi/Sigma and equally constrained *neutral*
-- leaves. A leaf equality must be justified by a separate conversion rule.
-- This is a necessary interface invariant, NOT a type equality checker.
inductive Neutral : Expr → Prop where
  | var : Neutral (.var i)
  | app : Neutral f → Neutral (.app f x)

open Yuta.Typing

inductive Aligned : Expr → Expr → Prop where
  | same : Aligned a a
  | neutral : Neutral x → Neutral y → (∀ c, headEntry c x = headEntry c y) → Aligned x y
  | pi : Aligned a a' → Aligned t t' →
      Aligned (.pi k b a t) (.pi k b a' t')
  | sigma : Aligned a a' → Aligned t t' →
      Aligned (.sigma b s a t) (.sigma b s a' t')

private theorem neutral_opaque {x} (h : Neutral x) :
    ¬ Family x ∧ ¬ Reusable x := by
  cases h <;> constructor
  all_goals intro h; cases h

theorem aligned_policy {a b} (h : Aligned a b) :
    (Family a ↔ Family b) ∧ (Reusable a ↔ Reusable b) := by
  induction h with
  | same => exact ⟨Iff.rfl, Iff.rfl⟩
  | neutral hx hy _ =>
    obtain ⟨f, r⟩ := neutral_opaque hx
    obtain ⟨g, s⟩ := neutral_opaque hy
    simp [f, r, g, s]
  | pi _ _ _ ht =>
    refine ⟨ht.1, ?_⟩
    constructor <;> intro h <;> cases h <;> exact .fn
  | sigma =>
    refine ⟨Iff.rfl, ?_⟩
    constructor <;> intro h <;> cases h <;> exact .both (by assumption) (by assumption)

private theorem same_head {c d : Context}
    (e : ∀ i, headShape c (.var i) = headShape d (.var i)) (x : Expr) :
    headShape c x = headShape d x := by
  induction x with
  | var i => exact e i
  | app _ _ ih _ => exact ih
  | _ => rfl

private theorem shape_ctx (x : Expr) {c d : Context}
    (e : ∀ i, headShape c (.var i) = headShape d (.var i)) :
    valueShape c x = valueShape d x := by
  induction x generalizing c d with
  | pi k b a t _ ih =>
    apply ih (c := (b,a)::c) (d := (b,a)::d)
    intro i
    cases i with
    | zero => rfl
    | succ i => exact e i
  | _ => simp only [valueShape, same_head e]

theorem aligned_conditions (h : Aligned a b) (c : Context) :
    valueShape c a = valueShape c b ∧ assumed c a = assumed c b ∧
    resultSort a = resultSort b := by
  induction h generalizing c with
  | same => simp
  | neutral hx hy he =>
    specialize he c
    cases hx <;> cases hy <;> simp only [valueShape, resultSort, assumed, headShape, he, and_self]
  | pi _ _ da ih =>
    refine ⟨Eq.trans (ih _).1 (shape_ctx _ ?_), rfl, (ih c).2.2⟩
    intro i
    cases i with
    | zero => simp [headShape,headEntry,(da c).2.2]
    | succ => rfl
  | sigma => exact ⟨rfl,rfl,rfl⟩

theorem aligned_binder {a b} (h : Aligned a b) (c : Context) (param : Binder) (u : Universe) :
    Admits c param a u ↔ Admits c param b u := by
  obtain ⟨r,s,p⟩ := aligned_conditions h c
  simp only [Admits, Allows, provider, r, s, p, (aligned_policy h).2]

theorem aligned_argument {a b} (h : Aligned a b) (p q : Position) (param : Binder) :
    Argument p param a q ↔ Argument p param b q := by
  simp only [Argument, (aligned_policy h).1]

-- Exercise the binder checker after exposing the relevant constructors.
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
  | neutral h _ _ => cases h
example : ¬ Aligned (sigma live lin natTy natTy) (sigma live token natTy natTy) := by
  intro h
  cases h with
  | neutral h _ _ => cases h

-- Short syntax with a longer head reduction. Formation of the source
-- can succeed even when there is too little fuel to decide reuse.
def U := Expr.sort (.type 0)
def doubleFn := lam ghost (arr ghost U U)
  (lam ghost U (app (.var 1) (app (.var 1) (.var 0))))
def longHead := app (app doubleFn (app doubleFn (app doubleFn
  (app doubleFn (lam ghost U (.var 0)))))) natTy
#guard result (formation longHead 16) == none
#guard result (formation (arr live longHead natTy) 17) == some .depthLimit
#guard result (formation (arr live longHead natTy) 64) == none

end Tests.TypeView
