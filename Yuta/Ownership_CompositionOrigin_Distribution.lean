import Yuta.Ownership_ParameterSafety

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

/-- Combining the arity criterion with the actual open capture account.
The unused part is existential, not set to zero. -/
theorem openCriterion (W : Wiring) (g : Ctx) (u : Uses) :
    (∀ n, W.ok 1 n ↔ n = 1 ∨ ∀ m, Funded g u m) ↔
    (W.ok 1 0 ↔ ∃ v, Budget g (plus (plus u u) v)) ∧
    (W.ok 1 2 ↔ ∃ v, Budget g (plus (plus u u) v)) ∧
    ∀ n, W.ok 1 n ↔ Generated (W.ok 1 2) (W.ok 1 0) 1 n := by
  rw [generated_iff,Composition.temporalSpatial]

variable {D : Fams} {S : Scope} {b : Grant} {a e t : Expr} {u : Uses}

theorem fixed (D : Fams) (S : Scope) (k : Calls) (b : Grant) (a t : Expr) (n : Nat) :
    Supports D.sig (marks S.ctx) (S.at_ (.pi k b a t)) n ↔ Usage.Small (clip n) k.val := by
  rw [supports_iff,atPi,Copyable.pi_iff,Usage.calls_iff]

/-- The declared arities agree with the abstract resource account.
This does not equate copying a handle with running its body. -/
theorem fixed_account {V : Type} (A : ResourceAlgebra.Tokens V) (k : Calls) (n : Nat) :
    Supports D.sig (marks S.ctx) (S.at_ (.pi k b a t)) n ↔
      ResourceSemantics.pays A (ContractBasis.flow k.val) n :=
  by rw [fixed,ResourceSemantics.pays_iff,← ResourceBalance.counts]; rfl

/-- The argument is paid separately. Only the captures are scaled by
the arities of the declared interface, leaving the surrounding bill intact. -/
theorem fixed_budget (D : Fams) (S : Scope) (k : Calls) (b : Grant) (a t : Expr) (u r : Uses) :
    (Demand.closure true (Reusable S.frame) k b u ∧ Budget S.frame (plus (tail u) r)) ↔
      Fits b (u 0) ∧ ∀ n, Supports D.sig (marks S.ctx) (S.at_ (.pi k b a t)) n →
        Budget S.frame (Decision.Total.Repeat.copies (tail u) r n) := by
  simp only [fixed]
  exact Decision.Total.Repeat.lambda_iff

/-- Precisely the requests where permission to reannotate changes
the answer for an already checked single-use lambda. -/
theorem gap (one : TermOK D S (.lam .once b a e) (.pi .once b a t) u) (n : Nat) :
    ((∃ k, TermOK D S (.lam k b a e) (.pi k b a t) u ∧
      Supports D.sig (marks S.ctx) (S.at_ (.pi k b a t)) n) ∧
      ¬ Supports D.sig (marks S.ctx) (S.at_ (.pi .once b a t)) n) ↔
      n ≠ 1 ∧ ∀ m, Funded S.frame u m := by
  rw [ParameterSafety.available one,fixed,Usage.calls_iff,← Composition.twice one.2.2,unlimited]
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

/-- The operational schedule requires exactly the stock of its summary. -/
theorem schedule_iff (f : Flow) (n x : Nat) : schedule f n x ↔ (f.iter n).need ≤ x := by
  induction n generalizing x with
  | zero => simp [schedule,Flow.iter,Flow.empty]
  | succ n ih =>
    rw [schedule,Flow.iter,← Flow.feasible]
    simp only [ih,← Flow.feasible,Flow.compose]
    grind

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
  simp only [schedule_iff]
  rw [← Flow.unlimited]
  exact ⟨fun h n => h (n+1),fun h n => by cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact h n⟩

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
