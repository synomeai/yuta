import Tests.ConvertCheck

namespace Tests.Expressiveness
open Yuta Yuta.Pilot Yuta.Pilot.Checker Yuta.Pilot.Examples Tests.Candidate
open Tests.ConvertCheck (higher aliasResult rejects)
open Tests.Elaborate (latent)

-- The two lengths are distinct binders. A computed length is pure here.
def packLength (len : Code) : Code :=
  .lam .unrestricted dataArg family (.lam .unrestricted live .nat
    (.lam .unrestricted live .nat
      (.lam .unrestricted lin (.app (.var 2) (.var 1))
        (.pair (buffer 3) len (.var 0)))))
def sameLength := packLength (.var 2)
def otherLength := packLength (.var 1)
def computedLength := packLength (.app idN (.var 2))

-- The callback arrives through a parameter. An explicit lambda can
-- check the codomain inside the binder without changing the provider.
def callback (adapt : Bool) : Code :=
  let given := if adapt then Code.lam .linear lin .nat (.app (.var 1) (.var 0))
               else Code.var 0
  .lam .unrestricted lin aliasResult (higher given)

-- Capturing the linear callback above forbids reusable closure formation.
def once (a : Code) := Code.pi .linear lin .nat a
def acceptOnce (f : Code) := Code.app (.lam .unrestricted lin (once .nat) (.var 0)) f
def linearCallback (adapt : Bool) : Code :=
  let given := if adapt then Code.lam .linear lin .nat (.app (.var 1) (.var 0))
               else Code.var 0
  .lam .unrestricted lin (once wrapped) (acceptOnce given)
def reusableCallback (adapt : Bool) : Code :=
  let given := if adapt then Code.lam .unrestricted lin .nat (.app (.var 1) (.var 0))
               else Code.var 0
  .lam .unrestricted live aliasResult (higher given)

-- An opaque family taking a type argument, as opposed to a Nat index.
def typeIndex (index : Code) := Code.lam .unrestricted dataArg Tests.Elaborate.family
  (.lam .unrestricted lin (.app (.var 0) index)
    (.app (.lam .unrestricted lin (.app (.var 1) .nat) (.var 0)) (.var 0)))

def outcome (c : Code) :=
  ((project 32 c).isOk,(Elab.check 32 c).isOk,(R4.Check.project 32 c).isOk)

#guard outcome sameLength == (true,true,true)
#guard outcome otherLength == (false,false,false)
#guard outcome computedLength == (false,false,false)
#guard outcome (forward dataArg) == (true,true,true)
#guard outcome (typeIndex .nat) == (true,true,true)
#guard outcome (typeIndex wrapped) == (false,true,false)
#guard outcome latent == (false,false,true)
#guard outcome (higher latent) == (false,false,true)
#guard outcome (linearCallback false) == (false,true,false)
#guard outcome (linearCallback true) == (false,true,true)
#guard outcome (reusableCallback false) == (false,true,false)
#guard outcome (reusableCallback true) == (false,true,true)
#guard outcome (callback true) == (false,false,false)
#guard outcome (Tests.Ownership.provider 2) == (false,false,false)
#guard outcome (Tests.Ownership.provider 3) == (true,true,true)
#guard outcome (Tests.Elaborate.packTy (Tests.Elaborate.aliasOf fn)) == (false,true,true)
#guard rejects computedLength .conversionRequired
#guard rejects (linearCallback false) .conversionRequired
#guard rejects (callback true) .mismatch
#guard rejects otherLength .conversionRequired

-- Congruence of arguments is missing even when the index computation is a
-- single beta step; extra fuel cannot extend the head-only relation.
theorem stuckFamily (i : Nat) (x y : Expr) (diff : x ≠ y) :
    ¬ Gate.Meet (.app (.var i) x) (.app (.var i) y) := by
  intro m
  have eq := Gate.rigidMeet (by intro _ h; cases h with | left s => cases s)
    (by intro _ h; cases h with | left s => cases s) m
  exact diff (Expr.app.inj eq).2

example : Head (.app (raw idN) (.var 2)) (.var 2) := .beta
example : ¬ Gate.Meet (.app (.var 3) (.app (raw idN) (.var 2)))
    (.app (.var 3) (.var 2)) := stuckFamily _ _ _ (by intro h; cases h)
example : ¬ Gate.Meet (raw aliasResult) (raw fn1) := by
  intro h
  have eq := (Gate.piRigid h).2.2.2
  contradiction

end Tests.Expressiveness
