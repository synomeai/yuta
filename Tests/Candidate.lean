import Candidate
import research.Conversion
import Tests.Preservation

namespace Tests.Candidate
open Yuta Yuta.Pilot Yuta.Pilot.Checker Yuta.Pilot.Examples

def accepts (e : Code) (a : Expr) (fuel := 32) := match check fuel e with
  | .ok t => t == a
  | _ => false
def fails (e : Code) (err : Error) (fuel := 32) := match check fuel e with
  | .error t => t == err
  | _ => false

def idN : Code := .lam .unrestricted live .nat (.var 0)
def id1 : Code := .lam .unrestricted lin .nat (.var 0)
def fn : Code := .pi .unrestricted live .nat .nat
def fn1 : Code := .pi .unrestricted lin .nat .nat
def small : Code := .sort (.type 0)
#guard accepts idN many
#guard accepts id1 L
#guard accepts (.lam .linear live .nat (.var 0)) once
#guard fails (.app idN (.var 42)) .unbound
#guard fails (.app idN idN) .mismatch
#guard fails (.app .nat .nat) .expectedPi
#guard fails (.lam .linear lin .nat idN) .usage
#guard fails (.lam .linear lin .nat (.lam .unrestricted live .nat (.var 1))) .capture
#guard fails (.lam .linear lin .nat (.app idN (.var 0))) .capture
#guard fails (.lam .linear lin fn1 (.app (.var 0) (.app (.var 0) (.var 1)))) .unbound
def twice : Code := .lam .unrestricted lin fn1 (.lam .linear lin .nat
  (.app (.var 1) (.app (.var 1) (.var 0))))
#guard fails twice .usage
#guard fails (.lam .linear lin idN (.var 0)) .expectedSort
#guard fails (.pi .linear live (.sort .prop) .nat) .missingFact

-- Compare precisely the same raw Pi terms with the old kernel's counterexample.
def body (f : Code) : Code := .app (.lam .unrestricted idx small idN)
  (.app (.lam .unrestricted idx fn1 .nat) f)
def before : Code := .app (.lam .unrestricted live fn1 (body (.var 0))) id1
def after := body id1
example : raw before = Tests.Preservation.source := rfl
example : raw after = Tests.Preservation.target := rfl
#guard accepts before many
#guard accepts after many
example : Accept [] Tests.Preservation.target many :=
  check_sound (fuel := 32) (code := after) (by rfl)

-- Calls inside a hidden application survive replacement.
def make (k : Usage) (z : Code) : Code :=
  .app (.lam .linear live fn (.lam k live fn (.lam k live fn z))) idN
def nestedIn (k : Usage) : Code := .app (.lam .unrestricted lin fn (make k (.var 3))) idN
#guard accepts (nestedIn .linear) result
#guard accepts (make .linear idN) result
#guard fails (nestedIn .unrestricted) .capture
#guard !(accepts (make .unrestricted idN) result)
example : raw (make .linear idN) = Gates.nestedTerm := rfl

def wrapped : Code := .app (.lam .unrestricted idx small (.var 0)) .nat
def abstractId (b : Binder) : Code :=
  .lam .unrestricted b small (.lam .unrestricted lin (.var 0) (.var 0))
def specializeNat := Code.app (abstractId dataArg) wrapped
#guard accepts specializeNat (Expr.instantiate out Gates.wrapped)
#guard fails specializeNat .exhausted 1
#guard fails (abstractId idx) .missingFact
#guard fails (.app (.lam .unrestricted both small .nat) (.pi .linear live .nat .nat)) .missingFact
#guard accepts (.app (.lam .unrestricted dataArg small .nat) (.pi .linear live .nat .nat)) U
#guard accepts (.lam .unrestricted live (.pi .unrestricted live .nat wrapped) (.var 0))
  (.pi .unrestricted live (.pi .unrestricted live n Gates.wrapped) (.pi .unrestricted live n Gates.wrapped))


def sink : Code := .pi .unrestricted ghost .nat .nat
def send (b : Binder) : Code :=
  .lam .unrestricted b .nat (.lam .linear live sink (.app (.var 0) (.var 1)))
def emitted (e : Code) (out : Option Expr) := match project 32 e with
  | .ok (_,p) => p == out
  | _ => false
#guard emitted (send ghost) (some ident)
#guard emitted (send lin) none
#guard emitted (.lam .unrestricted ghost .nat (.var 0)) none
#guard emitted (.lam .unrestricted lin .nat (.lam .linear idx .nat (.var 1))) (some ident)
#guard emitted before (some (.app (.lam live n ident) ident))
#guard emitted after (some ident)
#guard emitted specializeNat (some ident)
-- Proof of P → P, abstracted over P.
def proofId : Code := .lam .unrestricted idx (.sort .prop)
  (.lam .unrestricted ghost (.var 0) (.var 0))
#guard accepts proofId (.pi .unrestricted idx (.sort .prop)
  (.pi .unrestricted ghost (.var 0) (.var 1)))
#guard emitted proofId none

-- Public conditions are computed at the binder, but there is no general
-- conversion to replace an argument's type inside application yet.
def needConversion : Code :=
  .lam .unrestricted lin wrapped (.app id1 (.var 0))
#guard fails needConversion .mismatch

-- Same raw package as the second historical counterexample after substitution.
open Yuta.Pilot.Package
def schema : Schema := ⟨ghost,live,.pi .linear idx .nat fn,fn⟩
def first (k : Usage) : Code := .lam k idx .nat idN
example : Expr.pair schema.annotation (raw (first .linear)) (raw idN) =
    Tests.Preservation.opened := rfl

def packs (s : Schema) (x y : Code) := match pack 32 s x y with
  | .ok _ => true
  | .error _ => false
#guard packs schema (first .linear) idN
#guard !(packs schema (first .unrestricted) idN)

-- A hidden type and a linear value of precisely that type.
def existential : Schema := ⟨dataArg,lin,small,.var 0⟩
#guard packs existential fn idN
#guard !(packs existential fn id1)
#guard !(packs existential small idN)

def clientResult (e : Code) := match consume 32 existential fn idN e with
  | .ok ty => some ty.val
  | .error _ => none
#guard clientResult (.var 0) == some many
#guard clientResult idN == none
-- An abstract A is not known to be a function inside the client.
#guard clientResult (.app (.var 0) (.var 0)) == none

-- An identity of the hidden type needs no knowledge of its definition.
def opaqueUse : Code := .app (.lam .unrestricted lin (.var 1) (.var 0)) (.var 0)
#guard clientResult opaqueUse == some many

private def oldError (e : Code) (a : Expr) :=
  match Yuta.Check.check .run (raw e) a with
  | .ok _ => none
  | .error err => some err
#guard oldError before many == none
#guard oldError after many == some .linearAccess
#guard oldError (make .linear idN) result == some .mismatch
#guard oldError needConversion (.pi .unrestricted lin Gates.wrapped n) == some .mismatch
#guard oldError (send lin) (.pi .unrestricted lin n (.pi .linear live (raw sink) n)) ==
  some .linearAccess


-- First-class Sigma. Check both sides of the old captured redex through infer.
def ann : Code := .sigma ghost live (.pi .linear idx .nat fn) fn
def mk (v : Code) : Code := .pair ann (.lam .linear idx .nat v) idN
def captured : Code := .app (.lam .unrestricted ghost fn (mk (.var 1))) idN
example : raw captured = Tests.Preservation.captured := rfl
example : raw (mk idN) = Tests.Preservation.opened := rfl
#guard accepts captured Tests.Preservation.ann
#guard accepts (mk idN) Tests.Preservation.ann
#guard emitted captured (some (Conversion.oneField ident))
#guard emitted (mk idN) (some (Conversion.oneField ident))
#guard fails (.pair ann (first .unrestricted) idN) .mismatch

def box : Code := .sigma dataArg lin small (.var 0)
def boxed : Code := .pair box fn idN
def rebuilt : Code := .pair box (.var 1) (.var 0)
def relay : Code := .lam .unrestricted lin box (.unpack (.var 0) box rebuilt)
#guard accepts box (.sort (.type 1))
#guard accepts relay (.pi .unrestricted lin (raw box) (raw box))
#guard accepts (.app relay boxed) (raw box)
#guard accepts (.unpack boxed box rebuilt) (raw box)
#guard emitted boxed (some (Conversion.oneField ident))
#guard emitted (.unpack boxed box rebuilt)
  (some (.app (Conversion.oneField ident) (Conversion.wrap (Conversion.oneField (.var 0)))))
example : Accept [] (raw boxed) (raw box) :=
  accepted_unpack (check_sound (code := .unpack boxed box rebuilt) (fuel := 32) (by rfl))
#guard fails (.pair box fn id1) .mismatch
#guard fails (.unpack boxed fn (.var 0)) .mismatch
#guard fails (.unpack boxed (.var 1) (.var 0)) .unbound
#guard fails (.unpack boxed fn idN) .usage
#guard fails (.lam .unrestricted live box (.var 0)) .missingFact
#guard fails (.pair fn idN idN) .expectedSigma
#guard fails (.unpack idN fn idN) .expectedSigma

-- Both slots linear. Swap them, duplicate one, or drop both.
def duo : Code := .sigma lin lin fn fn
def bothFn : Code := .pair duo idN idN
def swap := Code.lam .unrestricted lin duo
  (.unpack (.var 0) duo (.pair duo (.var 0) (.var 1)))
#guard accepts swap (.pi .unrestricted lin (raw duo) (raw duo))
#guard emitted bothFn (some (Conversion.twoFields ident ident))
#guard fails (.unpack bothFn duo (.pair duo (.var 0) (.var 0))) .usage
#guard fails (.unpack bothFn fn idN) .usage
#guard accepts (.lam .unrestricted live (.sigma live live fn fn) (.var 0))
  (.pi .unrestricted live (.sigma live live many many) (.sigma live live many many))
-- A live linear value cannot disappear in a ghost field.
def hide (b : Binder) : Code := .lam .unrestricted b fn (.pair (.sigma ghost live fn fn) (.var 0) idN)
#guard emitted (hide lin) none
#guard emitted (hide ghost) (some (Conversion.oneField ident))
#guard emitted (.pair (.sigma live ghost fn fn) idN idN) (some (Conversion.oneField ident))
#guard emitted (.pair (.sigma ghost ghost fn fn) idN idN) (some Conversion.zeroFields)

-- Unknown F : Nat → Type. The second slot depends on the retained length.
def family : Code := .pi .unrestricted idx .nat small
def buffer (i : Nat) : Code := .sigma live lin .nat (.app (.var (i+1)) (.var 0))
def forward (b : Binder) : Code :=
  .lam .unrestricted b family (.lam .unrestricted lin (buffer 0)
    (.unpack (.var 0) (buffer 1) (.pair (buffer 3) (.var 1) (.var 0))))
def forwardTy := Expr.pi .unrestricted dataArg (raw family)
  (.pi .unrestricted lin (raw (buffer 0)) (raw (buffer 1)))
#guard accepts (forward dataArg) forwardTy
#guard fails (forward idx) .missingFact
-- Nested decomposition must move each slot, including the outer one.
def nestedPair : Code := .sigma lin lin duo fn
def deep : Code := .lam .unrestricted lin nestedPair
  (.unpack (.var 0) nestedPair
    (.unpack (.var 1) nestedPair (.pair nestedPair (.pair duo (.var 1) (.var 0)) (.var 2))))
#guard accepts deep (.pi .unrestricted lin (raw nestedPair) (raw nestedPair))

def op : Code := .pi .linear lin .nat .nat
def hidden : Code := .lam .unrestricted lin op (.pair (.sigma ghost live op fn)
  (.lam .linear lin .nat (.app (.var 1) (.var 0))) idN)
example : raw hidden = Tests.Preservation.hiddenOp := rfl
#guard emitted hidden none
def composed : Code := .lam .unrestricted live .nat
  (.unpack (.pair (.sigma lin live fn .nat) idN (.var 0)) .nat (.app (.var 1) (.var 0)))
def comp (v : Code) := Code.app (.lam .unrestricted idx small idN)
  (.app (.lam .unrestricted idx fn .nat) v)
def compBefore := Code.app (.lam .unrestricted live fn (comp (.var 0))) composed
example : raw compBefore = Tests.Preservation.composedSource := rfl
example : raw (comp composed) = Tests.Preservation.composedTarget := rfl
#guard accepts compBefore many
#guard accepts (comp composed) many
#guard oldError (comp composed) many == some .linearAccess

-- n and m are both Nat. A buffer F(n) cannot be tagged with m.
def withLength (lengthSlot : Nat) : Code :=
  .lam .unrestricted dataArg family (.lam .unrestricted live .nat
    (.lam .unrestricted live .nat
      (.lam .unrestricted lin (.app (.var 2) (.var 1))
        (.pair (buffer 3) (.var lengthSlot) (.var 0)))))
#guard accepts (withLength 2) (.pi .unrestricted dataArg (raw family)
  (.pi .unrestricted live n (.pi .unrestricted live n
    (.pi .unrestricted lin (.app (.var 2) (.var 1)) (raw (buffer 3))))))
#guard fails (withLength 1) .mismatch
end Tests.Candidate
