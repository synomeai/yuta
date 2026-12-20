import Yuta

namespace Tests.Check
open Yuta Yuta.Expr Yuta.Check

private def result {α : Type} : Except Yuta.Check.Error α → Option Yuta.Check.Error
  | .ok _ => none
  | .error e => some e

private def dataParam : Binder := ⟨.erase, .unrestricted, { value := true }⟩
private def ghost : Binder := ⟨.erase, .unrestricted, {}⟩
private def token : Binder := ⟨.erase, .linear, {}⟩
private def lin : Binder := ⟨.exist, .linear, {}⟩
private def free : Binder := ⟨.exist, .unrestricted, {}⟩
private def natTy := Expr.const "Nat"
private def type0 := Expr.sort (.type 0)
private def familyTy := pi .unrestricted ghost natTy type0
private def fn (a b : Expr) := pi .unrestricted free a b
private def atIndex (f i : Nat) := app (.var f) (.var i)

-- Π (F : Nat → Type₀) (n : Nat), F(n) ⊸ F(n)
private def keepTy := pi .unrestricted dataParam familyTy
  (pi .unrestricted ghost natTy
    (pi .unrestricted lin (atIndex 1 0) (atIndex 2 1)))
private def keep := lam dataParam familyTy
  (lam ghost natTy (lam lin (atIndex 1 0) (.var 0)))
#guard (formation keepTy).toOption == some (.type 1)
#guard result (check .run keep keepTy) == none
#guard result (check .index type0 type0) == some .mismatch
#guard result (check .index type0 (.sort (.type 1))) == none
#guard result (formation (.var 0)) == some .unbound
#guard result (formation (.const "Missing")) == some .unknown

-- The two open indices n and m are distinct even when the family is opaque.
private def mismatchTy := pi .unrestricted dataParam familyTy
  (pi .unrestricted ghost natTy (pi .unrestricted ghost natTy
    (pi .unrestricted lin (atIndex 2 1) (atIndex 3 1))))
private def wrong := lam dataParam familyTy (lam ghost natTy (lam ghost natTy
  (lam lin (atIndex 2 1) (.var 0))))
#guard result (check .run wrong mismatchTy) == some .mismatch
#guard result (formation (pi .unrestricted dataParam familyTy
  (pi .unrestricted lin natTy (atIndex 1 0)))) == some .linearAccess
#guard result (check .run (lam ghost natTy (.var 0))
  (pi .unrestricted ghost natTy natTy)) == some .erasedAccess
#guard result (check .run (lam free natTy (lam lin natTy (.var 1)))
  (fn natTy (pi .unrestricted lin natTy natTy))) == some .usage

-- A second lambda captures x, so its own call count must be linear.
private def captured := lam lin natTy (lam free natTy (.var 1))
private def captureTy (calls : Usage) := pi .unrestricted lin natTy
  (pi calls free natTy natTy)
#guard result (check .run captured (captureTy .linear)) == none
#guard result (check .run captured (captureTy .unrestricted)) == some .mismatch
-- Wrapper delegates to a linear function. It too can be called only once.
private def once := pi .linear free natTy natTy
private def wrap := lam lin once (lam free natTy (app (.var 1) (.var 0)))
#guard result (check .run wrap (pi .unrestricted lin once once)) == none
#guard result (check .run wrap (pi .unrestricted lin once (fn natTy natTy))) == some .mismatch
#guard result (formation (fn once natTy)) == some .reuse

-- A reusable function may be called twice, but a linear function may not.
private def twice (b : Binder) (a : Expr) := lam b a (lam free natTy
  (app (.var 1) (app (.var 1) (.var 0))))
#guard result (check .run (twice free (fn natTy natTy))
  (fn (fn natTy natTy) (fn natTy natTy))) == none
#guard result (check .run (twice lin once) (pi .unrestricted lin once once)) == some .capture

-- sink a b vs sink a a. In the second test group the two assumptions
-- are erased proofs of the same arbitrary P. Both count before erasure.
private def sinkTy (b : Binder) (a next : Expr) :=
  pi .unrestricted b a (pi .linear b next natTy)
private def sinkBody (b : Binder) (a next : Expr) (last : Nat) :=
  lam b a (lam b next (app (app (.var 2) (.var 1)) (.var last)))
private def pairTy := fn (sinkTy lin natTy natTy) (sinkTy lin natTy natTy)
private def pairTerm (last : Nat) :=
  lam free (sinkTy lin natTy natTy) (sinkBody lin natTy natTy last)
#guard result (check .run (pairTerm 0) pairTy) == none
#guard result (check .run (pairTerm 1) pairTy) == some .usage

private def proofTy := pi .unrestricted ghost (.sort .prop)
  (fn (sinkTy token (.var 0) (.var 1)) (sinkTy token (.var 1) (.var 2)))
private def proofTerm (last : Nat) := lam ghost (.sort .prop)
  (lam free (sinkTy token (.var 0) (.var 1))
    (sinkBody token (.var 1) (.var 2) last))
#guard result (check .run (proofTerm 0) proofTy) == none
#guard result (check .run (proofTerm 1) proofTy) == some .usage
#guard result (check .run (.letE free natTy (.var 0)) natTy) == some .unsupportedLet

-- With linear arguments the inner call can be passed to the outer one.
-- The duplicate use of the captured function is then detected at unbinding.
private def onceLin := pi .linear lin natTy natTy
private def composeSelf := lam lin onceLin (lam lin natTy
  (app (.var 1) (app (.var 1) (.var 0))))
#guard result (check .run composeSelf (pi .unrestricted lin onceLin onceLin)) == some .usage

-- Specialize F with the constant Nat family. The two applications in the
-- resulting signature are deliberately left unreduced in this fragment.
private def constNat := lam ghost natTy natTy
private def specialized := pi .unrestricted ghost natTy
  (pi .unrestricted lin (app constNat (.var 0)) (app constNat (.var 1)))
#guard result (check .run (app keep constNat) specialized) == none
private def polyId := lam dataParam type0 (lam lin (.var 0) (.var 0))
#guard result (check .run (app polyId natTy) (pi .unrestricted lin natTy natTy)) == none
#guard result (check .run polyId (pi .unrestricted dataParam type0
  (pi .unrestricted lin (.var 0) (.var 1)))) == none
#guard result (check .run (app polyId type0) (pi .unrestricted lin natTy natTy)) == some .mismatch

-- A proof term can return its erased evidence in proof position only.
private def proofId := lam ghost (.sort .prop) (lam token (.var 0) (.var 0))
private def proofIdTy := pi .unrestricted ghost (.sort .prop)
  (pi .unrestricted token (.var 0) (.var 1))
#guard result (check .proof proofId proofIdTy) == none
#guard result (check .run proofId proofIdTy) == some .phase

-- Erasing a proof does not turn a closure capturing it into a reusable one.
-- Given P and sink : (erase linear p : P) -> Nat, capture p for one call.
private def consume := pi .unrestricted token (.var 0) natTy
private def delay := lam ghost (.sort .prop) (lam free consume
  (lam token (.var 1) (lam free natTy (app (.var 2) (.var 1)))))
private def delayTy (calls : Usage) := pi .unrestricted ghost (.sort .prop)
  (fn consume (pi .unrestricted token (.var 1) (pi calls free natTy natTy)))
#guard result (check .run delay (delayTy .linear)) == none
#guard result (check .run delay (delayTy .unrestricted)) == some .mismatch

-- A lambda returning the captured proof h : P has a linear call
-- contract. That Pi is invalid in Prop even when immediately applied.
private def hiddenProof := lam ghost (.sort .prop) (lam ghost natTy
  (lam token (.var 1) (app (lam ghost natTy (.var 1)) (.var 1))))
private def hiddenTy := pi .unrestricted ghost (.sort .prop)
  (pi .unrestricted ghost natTy (pi .unrestricted token (.var 1) (.var 2)))
#guard result (formation hiddenTy) == none
#guard result (formation (pi .unrestricted ghost (.sort .prop)
  (pi .linear ghost natTy (.var 1)))) == some .phase
#guard result (check .proof hiddenProof hiddenTy) == some .phase
#guard result (check .proof (lam ghost (.sort .prop) (lam ghost natTy
  (lam token (.var 1) (.var 0)))) hiddenTy) == none
#guard result (check .run keep keepTy 1) == some .depthLimit
#guard result (check .run keep keepTy 16) == none

-- Derive the public judgment from the actual checker on a closed example.
example : Yuta.Typing.Closed .run keep keepTy :=
  check_sound (depth := 16) (by rfl)

end Tests.Check
