import research.ParameterSafety

/-! Kernel6 roadmap §3/5/6. Distinguish structural arity, fresh
argument calls, and choosing vs honoring a public signature. -/
namespace CompositionOrigin.Distribution
open Yuta Yuta.CopyDrop YutaUsage Yuta.Typing Yuta.Term Yuta.Metatheory
open Yuta.Structural Yuta.Admission Yuta.ClosureBalance

/-- An admissible policy with no weakening and no creation from zero.
The first extra output count may lie beyond any finite test suite. -/
def late (k : Nat) : Wiring where
  ok m n := m = n ∨ (0 < m ∧ m + k + 1 ≤ n)
  ident _ := .inl rfl
  seq := by intros; omega
  par := by intros; omega

theorem noBound (k : Nat) :
    (∀ m n, n ≤ k+1 → (linear.ok m n ↔ (late k).ok m n)) ∧
    ¬ linear.ok 1 (k+2) ∧ (late k).ok 1 (k+2) := by
  simp only [linear,late]
  constructor
  · intros; omega
  · omega

/-- Exact criterion for sharing a *single* bit R for every nonidentity
arity. This also specifies the missing generation hypothesis on row 1. -/
theorem unify (W : Wiring) (R : Prop) :
    (∀ n, W.ok 1 n ↔ n = 1 ∨ R) ↔
    (W.ok 1 0 ↔ R) ∧ (W.ok 1 2 ↔ R) ∧
    ∀ n, W.ok 1 n ↔ Generated (W.ok 1 2) (W.ok 1 0) 1 n := by
  simp only [exactGenerated]
  constructor
  · intro e
    simp only [e]
    refine ⟨by simp,by simp,?_⟩
    intro n
    by_cases r : R <;> simp [r] <;> omega
  · rintro ⟨d,c,h⟩ n
    rw [h,d,c]
    by_cases r : R <;> simp [r] <;> omega

/-- Combining the arity criterion with the actual open capture account.
The unused part is existential, not set to zero. -/
theorem openCriterion (W : Wiring) (g : Ctx) (u : Uses) :
    (∀ n, W.ok 1 n ↔ n = 1 ∨ ∀ m, Funded g u m) ↔
    (W.ok 1 0 ↔ ∃ v, Budget g (plus (plus u u) v)) ∧
    (W.ok 1 2 ↔ ∃ v, Budget g (plus (plus u u) v)) ∧
    ∀ n, W.ok 1 n ↔ Generated (W.ok 1 2) (W.ok 1 0) 1 n := by
  rw [unify,Composition.temporalSpatial]

variable {D : Fams} {S : Scope} {b : Grant} {a e t : Expr} {u : Uses}

theorem fixed (D : Fams) (S : Scope) (k : Calls) (b : Grant) (a t : Expr) (n : Nat) :
    Supports D.sig (marks S.ctx) (S.at_ (.pi k b a t)) n ↔ n = 1 ∨ k = .many := by
  rw [supports_iff,atPi,piCopy]

/-- Precisely the requests where permission to reannotate changes
the answer for an already checked single-use lambda. -/
theorem gap (one : TermOK D S (.lam .once b a e) (.pi .once b a t) u) (n : Nat) :
    ((∃ k, TermOK D S (.lam k b a e) (.pi k b a t) u ∧
      Supports D.sig (marks S.ctx) (S.at_ (.pi k b a t)) n) ∧
      ¬ Supports D.sig (marks S.ctx) (S.at_ (.pi .once b a t)) n) ↔
      n ≠ 1 ∧ ∀ m, Funded S.frame u m := by
  rw [ParameterSafety.available one,fixed,← Composition.twice one.2.2,unlimited]
  simp
  grind

/-- One use of an idle handle is not required to keep it around.
A disposal request, on the other hand, may fail. -/
theorem idle (a : ParameterSafety.Interface) :
    ParameterSafety.Can a 0 ∧ (ParameterSafety.Safe a [] ↔ a.discard) :=
  ⟨(ParameterSafety.calls a 0).mpr (.inr (Nat.zero_le _)),ParameterSafety.dropTest a⟩

namespace Time
open Yuta.ResourceBalance

def schedule (f : Flow) : Nat → Nat → Prop
  | 0, _ => True
  | n+1, x => ∃ y, f.rel x y ∧ schedule f n y

theorem draining (f : Flow) (loss : f.give < f.need) (n x : Nat)
    (ok : schedule f n x) : n ≤ x := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    obtain ⟨y,⟨_,e⟩,g⟩ := ok
    have := ih y g
    omega

/-- The initial reserve must suffice and net flow must be nonnegative.
Requiring equality instead would reject productive transitions. -/
theorem allCalls (f : Flow) (x : Nat) :
    (∀ m, schedule f m x) ↔ f.need ≤ x ∧ f.need ≤ f.give := by
  constructor
  · intro h
    obtain ⟨_,g,_⟩ := h 1
    refine ⟨g.1,?_⟩
    apply Classical.byContradiction; intro e
    have := draining f (by omega) (x+1) x (h _)
    omega
  · rintro ⟨a,b⟩ m
    induction m generalizing x with
    | zero => trivial
    | succ m ih =>
      exact ⟨x+f.give-f.need,⟨a,by omega⟩,ih _ (by omega)⟩

theorem balanced (f : Flow) (bounded : f.give ≤ f.need) :
    (∀ m, schedule f m f.need) ↔ f.seq f = f := by
  rw [allCalls,Flow.repeatable]
  omega

theorem productive :
    let f : Flow := ⟨1,2⟩
    (∀ m, schedule f m 1) ∧ f.seq f ≠ f := by
  dsimp only
  rw [allCalls,ne_eq,Flow.repeatable]
  decide
end Time
end CompositionOrigin.Distribution
