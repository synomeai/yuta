import Tests.Candidate

namespace Tests.ProofSharing
open Yuta Yuta.Pilot Yuta.Pilot.Checker Yuta.Pilot.Examples Tests.Candidate

def prop : Code := .sort .prop
def arrow (k : Usage) : Code := .pi k ghost (.var 0) (.var 1)

-- In both cases the evidence x is used exactly once. Only f is duplicated.
def applyProof (k : Usage) (slot : Binder) (repeatIt : Bool) : Code :=
  let use := Code.app (.var 1) (.var 0)
  .lam .unrestricted idx prop
    (.lam .unrestricted slot (arrow k)
      (.lam .linear ghost (.var 1) (if repeatIt then .app (.var 1) use else use)))

#guard fails (applyProof .linear idx true) .missingFact
#guard fails (applyProof .linear ghost true) .usage
#guard (check 32 (applyProof .linear ghost false)).isOk
#guard (check 32 (applyProof .unrestricted idx true)).isOk

-- Reproduce the previous contract exactly, including the inner lambda's calls.
def previous (k : Usage) : Code :=
  .lam .unrestricted idx prop (.lam .unrestricted idx (arrow k)
    (.lam .unrestricted ghost (.var 1) (.app (.var 1) (.app (.var 1) (.var 0)))))
#guard fails (previous .linear) .missingFact
#guard (check 32 (previous .unrestricted)).isOk

-- Wrapping the proposition in an identity must not grant sharing.
def aliasOf (p : Code) := Code.app (.lam .unrestricted idx prop (.var 0)) p
def stored (field : Binder) (a : Code) :=
  Code.pi .unrestricted idx prop (.sigma field live a .nat)
#guard fails (stored idx (arrow .linear)) .missingFact
#guard fails (stored idx (aliasOf (arrow .linear))) .missingFact
#guard (check 32 (stored ghost (arrow .linear))).isOk
#guard (check 32 (stored idx (aliasOf (arrow .unrestricted)))).isOk

-- K discards the second proof. Only Q must have share; P can be arbitrary.
def weakening (q : Binder) : Code :=
  .lam .unrestricted idx prop (.lam .unrestricted q prop
    (.lam .unrestricted ghost (.var 1) (.lam .linear idx (.var 1) (.var 1))))
#guard (check 32 (weakening shareOnly)).isOk
#guard fails (weakening idx) .missingFact
#guard fails (weakening dataArg) .provider

-- A consumer of arbitrary shareable propositions checks its input even
-- when its implementation never inspects the supplied proposition.
def ask (k : Usage) : Code := .lam .unrestricted idx prop
  (.app (.lam .unrestricted shareOnly prop .nat) (arrow k))
#guard (check 32 (ask .unrestricted)).isOk
#guard fails (ask .linear) .missingFact

def predTy : Code := .pi .unrestricted idx .nat prop
def atIndex (p : Binder) : Code := .lam .unrestricted p predTy
  (.lam .unrestricted idx .nat
    (.lam .unrestricted idx (.app (.var 1) (.var 0)) (.var 0)))
#guard (check 32 (atIndex shareOnly)).isOk
#guard fails (atIndex idx) .missingFact
#guard fails (atIndex dataArg) .provider

-- A reusable proof type cannot launder a captured linear assumption.
def promote (b : Binder) : Code := .lam .unrestricted shareOnly prop
  (.lam .unrestricted b (.var 0)
    (.app (.lam .unrestricted idx (.var 1) (.var 0)) (.var 0)))
#guard (check 32 (promote idx)).isOk
#guard fails (promote ghost) .capture

-- The earlier general identity does not require share. Its unrestricted
-- variant is still available when the parameter declares share.
def freeId (b : Binder) : Code :=
  .lam .unrestricted b prop (.lam .unrestricted idx (.var 0) (.var 0))
#guard (check 32 (freeId shareOnly)).isOk
#guard fails (freeId idx) .missingFact
#guard fails (.lam .unrestricted shareOnly prop (.lam .unrestricted live (.var 0) (.var 0))) .phase

-- Rejection is a property of the rules, not merely the search strategy.
theorem noFreeOnce {g : Ctx} {b s : Binder} {a t e z : Expr} {d : Bag}
    (free : b.usage = .unrestricted) :
    ¬ Has g (.lam b (.pi .linear s a t) e) z d := by
  intro q
  generalize he : Expr.lam b (.pi .linear s a t) e = v at q
  induction q <;> cases he
  case lam =>
    have ok : ∃ u, Allowed _ b (.pi .linear s a t) u := ⟨_,by assumption⟩
    obtain ⟨_,w⟩ := ok
    exact Usage.noConfusion (free.symm.trans w.onceLinear)
  case perm _ _ ih => exact ih rfl

-- An abstract permission carried beside a live address. No memory primitives
-- or permission issuers are assumed. Only the address survives projection.
def ticket (i : Nat) := Code.sigma ghost live (.var i) .nat
def relayTicket : Code := .lam .unrestricted idx prop
  (.lam .unrestricted lin (ticket 0)
    (.unpack (.var 0) (ticket 1) (.pair (ticket 3) (.var 1) (.var 0))))
#guard (check 32 relayTicket).isOk
#guard emitted relayTicket (some (Conversion.wrap (.app (.var 0)
  (Conversion.wrap (Conversion.oneField (.var 0))))))
#guard fails (.lam .unrestricted idx prop (.lam .unrestricted live (ticket 0) (.var 0))) .missingFact
def closure (k : Usage) : Code := .lam .unrestricted idx prop
  (.lam .unrestricted ghost (.var 0) (.lam k live .nat
    (.pair (ticket 2) (.var 1) (.var 0))))
#guard (check 32 (closure .linear)).isOk
#guard emitted (closure .linear) (some (Conversion.wrap (Conversion.oneField (.var 0))))
#guard fails (closure .unrestricted) .capture
-- The same test must fail even if P promises share: this particular p is linear.
#guard fails (.lam .unrestricted shareOnly prop
  (.lam .unrestricted ghost (.var 0) (.lam .unrestricted live .nat
    (.pair (ticket 2) (.var 1) (.var 0))))) .capture

end Tests.ProofSharing
