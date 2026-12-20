import Tests.K3Boundaries
import K2.Preservation

namespace Yuta.K2.Tests.Laws
open Resources Boundaries Conv Mixed K1

-- Raw typing alone cannot supply an accepted summary.
def discard : Term 0 := .lam .once .linear (.univ 0) (.univ 0)
example : Typed .nil discard (.pi .once .linear (.univ 0) (.univ 1)) :=
  .lam .univ .refl ⟨_,.refl,rfl⟩ .univ
example : ¬ ∃ A p, Accepted .nil discard A p := by
  rintro ⟨_,_,_,_,_,flow,_⟩
  cases flow with
  | lam body w _ =>
    cases body
    exact (by decide : ¬ Within .linear 0) w

-- Projectability is not invariant under symmetric definitional equality.
theorem boundary : Join noCode idOnce ∧ ¬ Executable .nil noCode onceTy ∧
    Executable .nil idOnce onceTy := by
  refine ⟨⟨_,.step .beta .refl,.refl⟩,?_,.bind true (.var 0),
    checkSound (fuel := 8) rfl,by trivial⟩
  rintro ⟨p,a,r⟩
  have h : Accepted .nil noCode onceTy
      (.app (.bind true (.bind true (.var 0))) .typeOnly) := checkSound (fuel := 8) rfl
  obtain ⟨_,s⟩ := summary_iff.mp a
  obtain ⟨_,u⟩ := summary_iff.mp h
  obtain ⟨_,_,rfl⟩ := s.unique u
  exact r.2

def erased : Term 0 := .app (.lam .once .ghostReuse (.univ 1) (wk idOnce)) (.univ 0)
#guard Conv.compile 8 .nil erased == some rid
example : Executable .nil erased onceTy :=
  ⟨.bind false (.bind true (.var 0)),checkSound (fuel := 8) rfl,by trivial⟩

-- Substitution of a reusable variable into an unused slot drops the estimate.
def g : Ctx 1 := .bind .nil .reuse (.univ 1)
def before : Term 1 := .app (.lam .once .reuse (.univ 1) (wk (wk idOnce))) (.var 0)
example : Step before (wk idOnce) := .beta
#guard (Conv.check 8 g before).isSome
#guard (Conv.check 8 g (wk idOnce)).isSome
#guard ((scan 8 g before).map fun a => (a.1 0).get 0) == some Q.many
#guard ((scan 8 g (wk idOnce)).map fun a => (a.1 0).get 0) == some Q.none

end Yuta.K2.Tests.Laws
