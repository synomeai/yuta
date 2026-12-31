import Yuta.Kernel.Terms
import Yuta.Kernel.Budget

/-! Consumption is local to a rule. A linear argument can be passed on
unchanged, so even a bill of exactly one is insufficient by itself. -/
namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory YutaUsage

theorem routeOnce {u v : Uses} {i : Nat} (one : (plus u v i).get 1 = .once) :
    ((u i).get 1 = .once ∧ (v i).get 1 = .none) ∨
    ((u i).get 1 = .none ∧ (v i).get 1 = .once) := by
  change (u i).get 1 + (v i).get 1 = .once at one
  generalize (u i).get 1 = x at *
  generalize (v i).get 1 = y at *
  cases x <;> cases y <;> revert one <;> decide

-- A paid prefix leaves no further run-time demand on this name.
def Last (u : Uses) (i : Nat) :=
  ∀ before after, u = plus before after → (before i).get 1 ≠ .none →
    (before i).get 1 = .once ∧ (after i).get 1 = .none

theorem lastOfOnce {u : Uses} {i} (one : (u i).get 1 = .once) : Last u i := by
  rintro before after rfl used
  exact (routeOnce one).resolve_right fun h => used h.1

/-- Inspect just the subject of the current elimination, never its children. -/
def subject : Expr → Option Nat
  | .app f _ | .split f _ _ | .elim _ _ _ _ f =>
    match f with
    | .var i => some i
    | _ => none
  | _ => none

/-- A reusable slot never grants exclusive ownership, even on a single read. -/
def Scope.consume (S : Scope) (t : Expr) : Option Nat :=
  (subject t).filter fun i => S.names[i]? == some (.linear)

theorem Scope.consume_iff {S : Scope} {t i} :
    S.consume t = some i ↔ subject t = some i ∧ S.names[i]? = some (.linear) := by
  simp [consume,Option.filter_eq_some_iff]

-- A mixed slot has a last use, but the consumer cannot assume exclusivity.
example {S : Scope} {t : Expr} {u : Uses} {i : Nat}
    (slot : S.names[i]? = some .mixed) (fit : Fits .mixed (u i)) :
    Last u i ∧ S.consume t ≠ some i := by
  refine ⟨lastOfOnce (fit.runtimeExact rfl), fun pick => ?_⟩
  have eq := slot.symm.trans (Scope.consume_iff.mp pick).2
  exact (by decide : Grant.mixed ≠ Grant.linear) (Option.some.inj eq)

/-- Split the actual two-channel demand, preserving the exact residual:
the argument, shifted body, or charge for all arms, respectively. -/
theorem Admit.useSplit {D S t u i} (h : Admit D S true t u) (atSlot : subject t = some i) :
    ∃ rest, u = plus (delta i) rest := by
  cases h <;> simp only [subject] at atSlot <;> try contradiction
  all_goals
    split at atSlot <;> try contradiction
    cases atSlot
    cases ‹Admit _ _ true (.var _) _›
    exact ⟨_,rfl⟩

theorem linearLast {S : Scope} {u i} (cap : Yuta.Typing.Budget S.frame u)
    (lin : S.names[i]? = some (.linear)) : Last u i := by
  have f := cap i ⟨.linear,.univ 0⟩ (by simp [Scope.frame,lin])
  exact lastOfOnce (f.runtimeExact rfl)

theorem Last.residual {u i} (h : Last u i) {rest} (split : u = plus (delta i) rest) :
    (rest i).get 1 = .none :=
  (h _ _ split (by simp [delta])).2

end Yuta.Admission
