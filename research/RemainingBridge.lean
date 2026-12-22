import research.Remaining
import Foundations.F4
import research.K80

/-! Cross-era research checks. No legacy imports in the current kernel. -/
namespace Remaining.Bridge

section Fill
open Yuta.K7
-- Specialize a completion test along an actual two-binder substitution.
-- F4.residual supplies typing; this identity also works for target tests.
theorem fill {n : Nat} (t : Term (n+2)) (x : Term n) (accept : Term n → Prop) :
    pull (fun y => inst (sub (under (single x)) t) y) accept =
    pull (fun y => unpack t x y) accept := by
  funext y
  simp only [pull,Function.comp_apply,Yuta.F4.stages]
end Fill

section Interaction
open Research.K76
variable {I : Type} {J : Interface I} {S V : I → Type} {E Z : Type} {i : I}

-- Keep the already emitted trace in the observation. A refusal carried by
-- the reply and a stuck interpreter have distinct residuals.
theorem afterReply (h : Handler J S V E Z) (s : S i)
    (c : J.Cmd i) (k : ∀ r, Comp J V (J.next c r))
    (post : List E × Z → Prop) (r : J.Reply c) (e : E) (t : S (J.next c r))
    (hs : h.step c s = some ⟨r,e,t⟩) :
    wp h (.ask c k) s post ↔
      ∃ z, run h (k r) t = some z ∧ pull (prepend e) post z := by
  rw [wp,hs]
  exact wpExact h (k r) t _

theorem stuck (h : Handler J S V E Z) (s : S i)
    (c : J.Cmd i) (k : ∀ r, Comp J V (J.next c r))
    (post : List E × Z → Prop) (hs : h.step c s = none) :
    ¬ wp h (.ask c k) s post := by simp [wp,hs]
end Interaction

section Usage
open Research.K80 Yuta.Mixed Yuta.K1
-- Comparing legal completions gives a preorder, equality is too strong
-- for replacement. Hidden consumption still has the K80 side condition.
theorem noHidden {n : Nat} (g : Env n) (v : Demand n) :
    (∀ r, pull (plus nilD) (OK g) r → pull (plus v) (OK g) r) ↔ Free g v :=
  hidden g v
end Usage
end Remaining.Bridge
