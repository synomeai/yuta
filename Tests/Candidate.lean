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
  (.lam .unrestricted idx (.var 0) (.var 0))
#guard accepts proofId (.pi .unrestricted idx (.sort .prop)
  (.pi .unrestricted idx (.var 0) (.var 1)))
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

end Tests.Candidate
