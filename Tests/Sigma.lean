import Yuta

/-! A hidden length and a linear payload, with no concrete buffer definition. -/
namespace Tests.Sigma
open Yuta Yuta.Expr Yuta.Check

def result {α : Type} : Except Yuta.Check.Error α → Option Yuta.Check.Error
  | .ok _ => none
  | .error e => some e

def natTy := Expr.const "Nat"
def live : Binder := ⟨.exist, .unrestricted, {}⟩
def dataParam : Binder := ⟨.erase, .unrestricted, { value := true }⟩
def ghost : Binder := ⟨.erase, .unrestricted, {}⟩
def lin : Binder := ⟨.exist, .linear, {}⟩
def token : Binder := ⟨.erase, .linear, {}⟩
def arr := pi .unrestricted
def family := arr ghost natTy (.sort (.type 0))
def atN (f n : Nat) := app (.var f) (.var n)
def pkg (f : Nat) (b : Binder := live) (s : Binder := lin) :=
  sigma b s natTy (atN (f+1) 0)
def wrapTy (t : Expr) := arr dataParam family t
def wrap (x : Expr) := lam dataParam family x

-- A producer knows F, n and x : F(n), but not the eventual client.
def storeTy (b s : Binder) := wrapTy (arr b natTy
  (arr s (atN 1 0) (pkg 2 b s)))
def store (b s : Binder) := wrap (lam b natTy
  (lam s (atN 1 0) (pair (pkg 2 b s) (.var 1) (.var 0))))

#guard result (check .run (store live lin) (storeTy live lin)) == none
#guard result (check .run (store ghost lin) (storeTy ghost lin)) == none
#guard result (check .run (store live token) (storeTy live token)) == none
example : Yuta.Typing.Closed .run (store live lin) (storeTy live lin) :=
  check_sound (depth := 32) (by rfl)

-- The client first receives the package, then a handler, then opens it.
def handler (f : Nat) (b : Binder) (out : Expr := natTy) :=
  arr b natTy (arr lin (atN (f+1) 0) out)
def laterTy (b : Binder) := wrapTy
  (arr lin (pkg 0 b) (pi .linear live (handler 1 b) natTy))
def later (b : Binder) := wrap (lam lin (pkg 0 b) (lam live (handler 1 b)
  (unpack (.var 1) (app (app (.var 2) (.var 1)) (.var 0)))))
#guard result (check .run (later live) (laterTy live)) == none
#guard result (check .run (later ghost) (laterTy ghost)) == none

-- Same final Nat, with a continuation chosen for the immediate call.
def cpsTy := wrapTy (arr live natTy (arr lin (atN 1 0)
  (pi .linear live (handler 2 live) natTy)))
def cps := wrap (lam live natTy (lam lin (atN 1 0)
  (lam live (handler 2 live) (app (app (.var 0) (.var 2)) (.var 1)))))
#guard result (check .run cps cpsTy) == none

-- A second client can return a repackaged value, with no dangling name.
def repackTy (b s : Binder) := wrapTy (arr lin (pkg 0 b s) (pkg 1 b s))
def repack (b s : Binder) := wrap (lam lin (pkg 0 b s)
  (unpack (.var 0) (pair (pkg 3 b s) (.var 1) (.var 0))))
#guard result (check .run (repack live lin) (repackTy live lin)) == none
#guard result (check .run (repack live token) (repackTy live token)) == none
#guard result (check .run (repack ghost lin) (repackTy ghost lin)) == none

-- Only the witness n is visible inside. F(n) cannot escape as such.
def project (b s : Binder) (body : Expr) :=
  wrap (lam lin (pkg 0 b s) (unpack (.var 0) body))
def toNat (b s : Binder) := wrapTy (arr lin (pkg 0 b s) natTy)
#guard result (check .run (project live lin (.var 0)) (toNat live lin)) == some .escapingIndex
#guard result (check .run (project live lin (.var 1)) (toNat live lin)) == some .usage
#guard result (check .run (project live token (.var 1)) (toNat live token)) == some .usage
#guard result (check .run (project ghost lin (.var 1)) (toNat ghost lin)) == some .erasedAccess
#guard result (check .run (project live token (.var 0)) (toNat live token)) == some .erasedAccess

-- Mixing n and m under an opaque family is invalid, even inside a pair.
def mixed (s : Binder) := wrap (lam live natTy (lam live natTy
  (lam s (atN 2 1) (pair (pkg 3 live s) (.var 1) (.var 0)))))
def mixedTy (s : Binder) := wrapTy (arr live natTy (arr live natTy
  (arr s (atN 2 1) (pkg 3 live s))))
#guard result (check .run (mixed lin) (mixedTy lin)) == some .mismatch
#guard result (check .run (mixed token) (mixedTy token)) == some .mismatch

-- Linearity is structural even if a field will be erased.
#guard result (formation (wrapTy (arr live (pkg 0) natTy))) == some .reuse
#guard result (formation (wrapTy (arr live (pkg 0 live token) natTy))) == some .reuse
#guard result (formation (arr live (sigma live live natTy natTy) natTy)) == none
#guard result (formation (wrapTy (pkg 0 lin lin))) == some .linearAccess

-- A linear first component cannot be dropped or repeated.
def two := sigma lin lin natTy natTy
def takeOne := lam lin two (unpack (.var 0) (.var 0))
#guard result (check .run takeOne (arr lin two natTy)) == some .usage
def duplicate := lam lin natTy (pair two (.var 0) (.var 0))
#guard result (check .run duplicate (arr lin natTy two)) == some .usage
def swap := lam lin two (unpack (.var 0) (pair two (.var 0) (.var 1)))
#guard result (check .run swap (arr lin two two)) == none
#guard result (check .run (lam lin natTy (pair natTy (.var 0) (.var 0)))
  (arr lin natTy natTy)) == some .expectedSigma
#guard result (check .run (lam lin natTy (unpack (.var 0) (.var 0)))
  (arr lin natTy natTy)) == some .expectedSigma
#guard instantiate (unpack (.var 0) (app (.var 2) (.var 0))) (.var 1) ==
  unpack (.var 1) (app (.var 3) (.var 0))
-- Stored CPS encoding. R : Type₀ is chosen later by the consumer.
-- Both abstractions capture the payload, so both are one-shot.
def church (f : Nat) := pi .linear dataParam (.sort (.type 0))
  (pi .linear lin (handler (f+1) live (.var 2)) (.var 1))
def saveCps := wrap (lam live natTy (lam lin (atN 1 0)
  (lam dataParam (.sort (.type 0)) (lam lin (handler 3 live (.var 2))
    (app (app (.var 0) (.var 3)) (.var 2))))))
def saveCpsTy := wrapTy (arr live natTy (arr lin (atN 1 0) (church 2)))
#guard result (check .run saveCps saveCpsTy) == none
def useCps := wrap (lam lin (church 0) (lam live (handler 1 live)
  (app (app (.var 1) natTy) (.var 0))))
def useCpsTy := wrapTy (arr lin (church 0) (pi .linear live (handler 1 live) natTy))
#guard result (check .run useCps useCpsTy) == none
-- Compare at a concrete closed family, leaving its applications unreduced.
def fixed := lam ghost natTy natTy
#guard (formation (instantiate (church 0) fixed)).toOption == some (.type 1)
#guard (formation (instantiate (pkg 0) fixed)).toOption == some (.type 0)
end Tests.Sigma
