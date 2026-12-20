import Tests.K2Convert
import research.ReuseBoundary

namespace Yuta.K2.Tests.Reuse
open Conv Conv.ReuseBoundary Resources Mixed K1

-- A closed expression can be repeated even if each result is single-use.
example : Fits (modes .nil) .reuse (fun _ => 0) ∧ ¬ Share onceTy :=
  ⟨liveIff.mpr ((repeat_iff _ _).mpr (fun i => Fin.elim0 i)),onceDenied⟩
#guard (Conv.verify 8 .nil idOnce onceTy).isSome
#guard (Conv.check 8 .nil promote).isNone

-- A factory consumes a linear slot and returns a many-call identity.
def manyTy := funTy .many
def factory : Term 0 := .pi .once .linear onceTy (wk manyTy)
def ctx : Ctx 1 := .bind .nil .linear factory
def get : Term 1 := .app (.var 0) (wk idOnce)
def useTwice : Term 1 := .lam .once .reuse (wk manyTy)
  (.lam .once .linear (.univ 0) (.app (.var 1) (.app (.var 1) (.var 0))))
def getTwice : Term 1 := .lam .once .linear (.univ 0)
  (.app (wk get) (.app (wk get) (.var 0)))

#guard (Conv.compile 8 ctx get).isSome
#guard (Conv.infer 8 ctx getTwice).isSome
#guard (Conv.check 8 ctx getTwice).isNone
-- Even as a single argument the current upper-bound rule scales get by ω.
#guard (Conv.infer 8 ctx (.app useTwice get)).isSome
#guard (Conv.check 8 ctx (.app useTwice get)).isNone
#guard (Conv.compile 8 .nil (.app (.lam .once .reuse manyTy
  (.lam .once .linear (.univ 0) (.app (.var 1) (.app (.var 1) (.var 0)))))
  (.lam .many .linear (.univ 0) (.var 0)))).isSome

theorem shareWithoutRepeat :
    ∃ A v p, Summary ctx get A v p ∧ Share A ∧ ¬ Fits (modes ctx) .reuse v := by
  have a : Accepted ctx get (wk manyTy) (.app (.var 0) (.bind true (.var 0))) :=
    checkSound (fuel := 8) rfl
  obtain ⟨v,s⟩ := summary_iff.mp a
  refine ⟨_,_,_,s,⟨_,.refl,rfl⟩,?_⟩
  intro fit
  have z := noCapture (liveIff.mp fit) 0 (.inl rfl)
  have low : 1 ≤ rank ((v 0).get 0) := s.ok.1 0 0
  rw [z] at low
  contradiction

-- The same demand can be harmless under erasure but illegal at runtime.
example : Fits (modes types) .ghostReuse (basis 0) ∧
    ¬ Fits (modes types) .reuse (basis 0) := by
  constructor
  · apply ghostIff.mpr
    intro i
    have : i = 0 := by omega
    subst i; exact .inl rfl
  · intro h
    have z := (liveGhost.mp h).2 0 rfl
    simp [basis] at z

end Yuta.K2.Tests.Reuse
