import Tests.K4Acquisition
import research.OpenHandoff

namespace Yuta.K2.Tests.Open
open Conv Conv.Acquisition Resources Acquisition

-- Provider and seed occupy distinct linear slots. Its one-shot callback
-- may capture the seed, and apply the result twice to it.
def two := Ctx.bind cpsCtx .linear (wk onceTy)
def twice (i : Fin 3) : Term 3 := .app (.var 0) (.app (.var 0) (.var i))
def program (k : Calls) : Term 2 :=
  .app (.var 1) (.lam k .reuse (wk (wk F)) (twice 1))
#guard (Conv.compile 8 two (program .once)).isSome
#guard (Conv.check 8 two (program .many)).isNone
def rest := Ctx.bind .nil .linear onceTy
def body : Term 2 := .app (.var 0) (.app (.var 0) (.var 1))
#guard (Conv.compile 8 rest (inst body (wk result))).isSome

-- Match the many type too, isolating the capture check.
def manyCont : Term 0 := .pi .many .reuse F (wk onceTy)
def manyProvider : Term 0 := .pi .once .linear manyCont (wk onceTy)
def twoMany := Ctx.bind (.bind .nil .linear manyProvider) .linear (wk onceTy)
#guard (Conv.infer 8 twoMany (program .many)).isSome
#guard (Conv.check 8 twoMany (program .many)).isNone

-- An endomorphism issued under a linear binding, and a linear seed.
def linearResult := Ctx.bind rest .linear (wk F)
#guard (Conv.infer 8 linearResult body).isSome
#guard (Conv.check 8 linearResult body).isNone
#guard (Conv.check 8 linearResult (.var 1)).isNone
#guard (Conv.compile 8 linearResult (.app (.var 0) (.var 1))).isSome
-- One-shot type as well as a linear binder.
def onceF : Term 0 := .pi .once .linear onceTy (wk onceTy)
def onceResult := Ctx.bind rest .linear (wk onceF)
#guard (Conv.infer 8 onceResult body).isSome
#guard (Conv.check 8 onceResult body).isNone
#guard (Conv.compile 8 onceResult (.app (.var 0) (.var 1))).isSome
#guard (Conv.check 8 (.bind rest .reuse (wk onceF)) body).isNone

-- B : F -> Type, make : (x : F) -> B x, answer : F (erased).
def family := Ctx.bind .nil .ghostReuse (.pi .many .ghostReuse F (.univ 0))
def make := Ctx.bind family .linear
  (.pi .once .ghostReuse (wk F) (.app (.var 1) (.var 0)))
def scope := Ctx.bind make .ghostReuse (wk (wk F))
def build : Term 3 := .app (.var 1) (.var 0)
def indexed : Term 3 := .app (.var 2) (.var 0)
def value : Term 2 := wk (wk result)
def alt : Term 2 := wk (wk (.lam .many .linear onceTy
  (.lam .once .linear (.univ 0) (.app (.var 1) (.var 0)))))
def kept : Code 1 := .var 0
#guard (Conv.verify 8 scope build indexed).isSome
#guard (Conv.verify 8 make (inst build value) (inst indexed value)).isSome
#guard (Conv.verify 8 make (inst build alt) (inst indexed alt)).isSome
#guard (Conv.verify 8 make (inst build value) (inst indexed alt)).isNone
#guard Conv.compile 8 scope build == some kept
#guard Conv.compile 8 make (inst build value) == some kept
#guard Conv.compile 8 make (inst build alt) == some kept

-- The two ground indices are distinct even with unlimited beta conversion.
private theorem rigid {n : Nat} {a z : Term n}
    (nf : ∀ {y}, Step a y → False) (p : Path a z) : z = a := by
  cases p with
  | refl => rfl
  | step h => exact (nf h).elim

example : ¬ Join (inst indexed value) (inst indexed alt) := by
  rintro ⟨z,l,r⟩
  have a := rigid (a := inst indexed value) (by
    intro y h
    change Step (.app (.var 1) (.lam .many .linear
      (.pi .once .linear (.univ 0) (.univ 0)) (.var 0) : Term 2)) y at h
    repeat (first | cases ‹Step _ _›)) l
  have b := rigid (a := inst indexed alt) (by
    intro y h
    change Step (.app (.var 1) (.lam .many .linear
      (.pi .once .linear (.univ 0) (.univ 0))
      (.lam .once .linear (.univ 0) (.app (.var 1) (.var 0))) : Term 2)) y at h
    repeat (first | cases ‹Step _ _›)) r
  have := a.symm.trans b
  contradiction

-- Delay handing over the linear seed until the provider has selected
-- a handler. Both handlers accept the seed; neither captures it.
def onSuccess : Term 0 := .lam .many .reuse F
  (.lam .many .linear (wk onceTy) (.app (.var 1) (.app (.var 1) (.var 0))))
def onFailure : Term 0 := result
def choose : Term 0 := .pi .once .reuse (.pi .many .reuse F (wk F))
  (wk (.pi .once .reuse F (wk F)))
def chooseCtx := Ctx.bind (.bind .nil .linear choose) .linear (wk onceTy)
def routed : Term 2 := .app
  (.app (.app (.var 1) (wk (wk onSuccess))) (wk (wk onFailure))) (.var 0)
#guard (Conv.verify 8 chooseCtx routed (wk (wk onceTy))).isSome
#guard (Conv.compile 8 chooseCtx routed).isSome

end Yuta.K2.Tests.Open
