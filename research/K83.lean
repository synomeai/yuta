import research.K81Ticket

namespace Research.K83
open Yuta.K7 Yuta.Mixed K81.Ticket

-- F, old, new, A. An abstract provider hands back the same live payload
-- with a witness at the new index. The refusal branch has a real binder.
def base := Ctx.bind names .ghostReuse (.univ 0)
def ticket (i : Fin 4) : Term 4 :=
  .sigma .linear .erased (.var 0) (wk (.app (.var 3) (.var i)))
def service := Ctx.bind base .reuse (K70.Borrow.arrow (ticket 2) (ticket 1))
def input := Ctx.bind service .linear (wk (ticket 2))
def out (i : Fin 4) := wk (wk (ticket i))
def returned : Term 6 := .app (.var 1) (.var 0)
def retry (i : Fin 4) (x y : Term 8) : Term 6 :=
  .split returned (wk (out i)) (.pack (wk (wk (out i))) x y)
def ok := retry 1 (.var 1) (.var 0)
def checkAt (i : Fin 4) (x : Term 6) := K80.testExit 24 input (out i) x K80.nilD

theorem accepts : checkAt 1 ok = true := by decide +kernel
theorem oldIndex : checkAt 2 (retry 2 (.var 1) (.var 0)) = false := by decide +kernel
theorem reused : checkAt 2 (.split returned (wk (out 2)) (.var 2)) = false := by decide +kernel
theorem leak : checkAt 1 (retry 1 (.var 0) (.var 1)) = false := by decide +kernel

-- Same type, wrong multiplicity: use the input twice or discard the returned fields.
def twice : Term 6 := .pack (K70.Borrow.pair (out 1) (out 1)) returned returned
theorem duplicate : K80.testExit 24 input (K70.Borrow.pair (out 1) (out 1)) twice K80.nilD = false :=
  by decide +kernel

def code : Code := .split (.app (.var 1) (.var 0)) (.pack (some (.var 0)) none)
theorem emitted : compile 24 input ok = some code := by rfl
def payload (a : Nat) := Value.pair (some (.atom a)) none
def env (a : Nat) := [payload a,Value.closure (.var 0) []]
theorem identityRun (a : Nat) : (compile 24 input ok).bind (run 12 (env a)) =
    some (payload a) := by rw [emitted]; rfl
end Research.K83

namespace Research.K83
open Yuta.K7 Yuta.Mixed K70.Borrow

-- Provider chooses an existential name, hidden from the caller.
-- The inner split uses the name bound by the outer split in the witness type.
def origin := Ctx.bind (.bind family .ghostReuse key) .ghostReuse (.univ 0)
def initial : Term 3 := .sigma .linear .erased (.var 0) (wk (.app (.var 2) (.var 1)))
def hidden : Term 3 := .sigma .ghostReuse .linear key
  (.sigma .linear .erased (.var 1) (wk (.app (.var 3) (.var 0))))
def scopeX := Ctx.bind (.bind origin .reuse (arrow initial hidden)) .linear (wk initial)
def goalX := wk (wk hidden)
def repack (name : Fin 9) : Term 5 :=
  .split (.app (.var 1) (.var 0)) (wk goalX)
    (.split (.var 0) (wk (wk (wk goalX)))
      (.pack (wk (wk (wk (wk goalX)))) (.var name)
        (.pack (.sigma .linear .erased (.var 6) (wk (.app (.var 8) (.var name))))
          (.var 1) (.var 0))))
theorem hiddenOK : K80.testExit 28 scopeX goalX (repack 3) K80.nilD = true := by decide +kernel
theorem substituteOld : K80.testExit 28 scopeX goalX (repack 7) K80.nilD = false := by decide +kernel
def codeX : Code := .split (.app (.var 1) (.var 0))
  (.split (.var 0) (.pack none (some (.pack (some (.var 0)) none))))
theorem emittedX : compile 28 scopeX (repack 3) = some codeX := by rfl
def wrapped (a : Nat) := Value.pair none (some (payload a))
theorem hiddenRun (a : Nat) :
    (compile 28 scopeX (repack 3)).bind (run 12
      [payload a,.closure (.pack none (some (.var 0))) []]) = some (wrapped a) := by
  rw [emittedX]; rfl
end Research.K83

namespace Research.K83.Tag
open Yuta.K7
-- Same public payload, distinct reusable tags. Compare actual K7 projection.
def scope := Ctx.bind (.bind (.bind (.bind .nil .ghostReuse (.univ 0))
  .reuse K70.Borrow.key) .reuse K70.Borrow.key) .linear (.var 2)
def packet (liveTag : Bool) (i : Fin 4) : Term 4 :=
  .pack (.sigma (if liveTag then .reuse else .ghostReuse) .linear K70.Borrow.key (.var 4))
    (.var i) (.var 0)
def emitTag (b : Bool) (i : Fin 4) := compile 20 scope (packet b i)
theorem forgotten : emitTag false 1 = some (.pack none (some (.var 0))) ∧
    emitTag false 1 = emitTag false 2 := by constructor <;> rfl
theorem retained : emitTag true 1 = some (.pack (some (.var 1)) (some (.var 0))) ∧
    emitTag true 2 = some (.pack (some (.var 2)) (some (.var 0))) := by constructor <;> rfl
end Research.K83.Tag
