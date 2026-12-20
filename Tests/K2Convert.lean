import Tests.K2Resources

namespace Yuta.K2.Tests
open Resources
-- Unlike exact inference, conversion accepts the expected unreduced index.
#guard (Conv.verify 8 withType atType (familyAt redex)).isSome
#guard (Conv.verify 0 withType atType (familyAt redex)).isNone
#guard (Conv.verify 8 withType atType (familyAt (.var 1))).isNone
#guard (Conv.verify 8 withType atType (.univ 0)).isNone
#guard (Conv.verify 8 .nil poly idTy).isSome

-- Expose a Pi via beta before checking its use at a call site.
def alias (a : Term n) : Term n :=
  .app (.lam .many .ghostReuse (.univ 1) (.var 0)) a
def funTy (k : Calls) : Term 0 := .pi k .linear (.univ 0) (.univ 0)
def argument : Term 1 := .univ 0
-- Type 0 itself has type Type 1, so use a distinct domain here.
def takesType : Term 0 := .pi .once .linear (.univ 1) (.univ 1)
def viaAlias : Ctx 1 :=
  .bind .nil .linear (.app (.lam .many .ghostReuse (.univ 2) (.var 0)) takesType)
#guard (Conv.check 8 viaAlias (.app (.var 0) argument)).isSome
#guard (Conv.verify 8 .nil idOnce (alias onceTy)).isSome
#guard (Conv.verify 8 .nil idOnce (alias (funTy .many))).isNone
#guard (Conv.verify 8 .nil idOnce (.pi .once .erased (.univ 0) (.univ 0))).isNone
#guard (Conv.check 8 (.bind .nil .reuse (alias onceTy)) (.var 0)).isNone
#guard (Conv.check 8 (.bind .nil .reuse (alias (funTy .many))) (.var 0)).isSome
#guard (Conv.check 8 env (closure .many)).isNone
#guard (Conv.check 8 ticket (capturedTicket .many)).isNone
#guard (Conv.check 8 ticket twice).isNone
#guard (Conv.check 8 .nil promote).isNone
#guard (Conv.check 8 badCtx (.univ 0)).isNone

-- A conversion at the argument boundary, inside an application.
def applyAlias : Term 0 := .app (.lam .many .linear (alias onceTy) (.var 0)) idOnce
#guard (check .nil applyAlias).isNone
#guard (Conv.check 8 .nil applyAlias).isSome

def rid : Conv.Code 0 := .lam (.var 0)
#guard Conv.compile 8 .nil poly == some rid
#guard Conv.compile 8 .nil applyAlias == some (.app rid rid)
#guard ((Conv.compile 8 .nil applyAlias).bind (Conv.Code.run 1)) == some rid
#guard (Conv.Code.run 0 (.app rid rid)).isNone
#guard (Conv.compile 8 .nil idTy).isNone
#guard (Conv.compile 8 .nil (.univ 0)).isNone
#guard Conv.compile 8 ticket send == some (.var 0 : Conv.Code 1)
#guard Conv.compile 8 ticket (capturedTicket .once) ==
  some (.lam (.app (.var 1) (.var 0)))
#guard (Conv.compile 8 ticket (.var 0)).isNone

-- A discarded binder inside a retained one must not capture the outer x.
def nested : Term 0 :=
  .lam .many .linear (.univ 0) (.lam .once .ghostReuse (.univ 1) (.var 1))
#guard Conv.compile 8 .nil nested == some rid

def ignoreTy : Term 0 :=
  .lam .many .ghostReuse (.univ 1) (.lam .once .linear (.univ 0) (.var 0))
#guard Conv.compile 8 .nil (.app ignoreTy (.univ 0)) == some rid
#guard Conv.compile 8 .nil (.app ignoreTy onceTy) == some rid

-- Distinct, well-formed opaque indices must remain distinct.
def other : Ctx 4 := .bind withType .ghostReuse (.univ 0)
def callA : Term 4 := .app (.var 2) (.var 1)
def atB : Term 4 := .app (.var 3) (.var 0)
#guard Conv.isType 8 other atB
#guard (Conv.check 8 other callA).isSome
#guard (Conv.verify 8 other callA atB).isNone

-- Evaluate the projection of a typed beta step and compare with its reduct.
example : Step applyAlias idOnce := .beta
example : (Conv.compile 8 .nil applyAlias).bind (Conv.Code.run 1) =
    Conv.compile 8 .nil idOnce := by decide

end Yuta.K2.Tests
