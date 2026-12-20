import Tests.K2Convert

/-! K3 preflight. Separate raw inferred types, bounded checking and
    executable projection. These are observations of K2f, not new rules. -/
namespace Yuta.K2.Tests.Boundaries
open Resources

-- The exact result of inference changes even for a head beta step.
def argCtx : Ctx 1 := .bind .nil .linear (alias onceTy)
def passed : Term 1 := .app (.lam .many .linear (wk onceTy) (.var 0)) (.var 0)
example : Step passed (.var 0) := .beta
#guard (Conv.check 8 argCtx passed).map Prod.fst == some (wk onceTy)
#guard (Conv.check 8 argCtx (.var 0)).map Prod.fst == some (wk (alias onceTy))
#guard (Conv.verify 8 argCtx (.var 0) (wk onceTy)).isSome

theorem exactLost :
    (∃ p, Conv.Accepted argCtx passed (wk onceTy) p) ∧
    Step passed (.var 0) ∧ ¬ Conv.Typed argCtx (.var 0) (wk onceTy) := by
  refine ⟨⟨.app (.bind true (.var 0)) (.var 0),Conv.checkSound (fuel := 8) rfl⟩,
    .beta,?_⟩
  intro h; cases h

-- Both sides are closed. An unused live argument is a universe with
-- no Code node. The result of the application is an ordinary function.
def noCode : Term 0 := .app (.lam .once .reuse (.univ 1) (wk idOnce)) (.univ 0)
example : Step noCode idOnce := .beta
#guard (Conv.verify 8 .nil noCode onceTy).isSome
#guard (Conv.compile 8 .nil noCode).isNone
#guard Conv.compile 8 .nil idOnce == some rid
theorem noCodeAtAnyBudget (fuel : Nat) : Conv.compile fuel .nil noCode = none := by
  cases e : Conv.compile fuel .nil noCode with
  | none => rfl
  | some c =>
    obtain ⟨_,_,h,em⟩ := Conv.compileSound e
    obtain ⟨_,use,_⟩ := h.use
    cases use with
    | app hf path fn arg =>
      cases hf
      obtain ⟨_,_,eq⟩ := path.piHead
      cases eq
      cases arg
      simp [Conv.applyPlan,Conv.live,Conv.emit] at em

-- A finite comparison can succeed, then miss, then succeed. The same
-- issue occurs without an expected type, on a closed executable lambda.
def domain : Term 0 := .pi .once .linear (alias (.univ 0)) (.univ 0)
def budgetCase : Term 0 := .lam .once .linear (alias domain)
  (.app (.lam .once .linear (wk domain) (.var 0)) (.var 0))
def accepts (fuel : Nat) := (Conv.check fuel .nil budgetCase).isSome
theorem notMonotone : accepts 1 = true ∧ accepts 2 = false ∧ accepts 3 = true := by decide
#guard [1,2,3].map accepts == [true,false,true]
#guard (Conv.compile 1 .nil budgetCase).isSome
#guard (Conv.compile 1 .nil budgetCase) == (Conv.compile 3 .nil budgetCase)

end Yuta.K2.Tests.Boundaries
