import Tests.Architecture
import Tests.TypeView

/-! Bounded comparison of explicit abstract type requirements. This
    experiment exports permissions, never the private representation.
    Only closed small types and constant type families are sampled. -/
namespace Tests.PublicUse
open Yuta Yuta.Expr Yuta.Check Tests.Sigma Tests.Architecture Tests.Axes

-- Given a checked small type, ask the existing binder rules what they allow.
-- Distinguish an unsupported observation from a definite refusal.
structure Offer where
  runtime : Bool
  share : Bool
  deriving DecidableEq, Repr

def permit (b : Binder) (a : Expr) : Option Bool :=
  match formation (arr b a natTy) with
  | .ok _ => some true
  | .error .phase | .error .reuse => some false
  | _ => none

def offer (a : Expr) : Option Offer := do
  guard ((formation a).toOption == some (.type 0))
  let h ← Yuta.TypeView.view 16 a
  return ⟨← permit lin h, ← permit ghost h⟩

inductive Need where
  | phantom | erased | move | duplicate

def fits (o : Offer) : Need → Bool
  | .phantom | .erased => true
  | .move => o.runtime
  | .duplicate => o.runtime && o.share

-- The oracle sees the chosen representation and the client's entire type.
-- No implementation of a duplicator is required to check its signature.
def request : Need → Expr
  | .phantom => natTy
  | .erased => keepsGhost
  | .move => endo
  | .duplicate => arr live (.var 0) (sigma lin lin (.var 1) (.var 2))

def compare (a : Expr) (n : Need) : Bool :=
  match offer a, formation (instantiate (request n) a) with
  | some o, .ok _ => fits o n
  | some o, .error .phase | some o, .error .reuse => !(fits o n)
  | _, _ => false

def providers := [natTy, propositions, fnTy .linear, fnTy .unrestricted,
  bundle ghost, bundle token, two]
def clients := [Need.phantom, .erased, .move, .duplicate]
#guard providers.all fun a => clients.all (compare a)
#guard offer natTy == some ⟨true,true⟩
#guard offer propositions == some ⟨false,true⟩
#guard offer two == some ⟨true,false⟩
#guard offer (fnTy .linear) == offer (bundle token)
#guard offer (fnTy .unrestricted) == offer (bundle ghost)
#guard offer (.var 0) == none
#guard offer smallU == none

-- For constant families check the body is closed independently of the
-- index. One sample at a specific index cannot certify a varying family.
def constantOffer : Expr → Option Offer
  | f@(.lam _ _ body) =>
    if ok (check .index f family) && inScope 0 body then offer body else none
  | _ => none
#guard providers.all fun a =>
  let f := lam ghost natTy a
  constantOffer f == offer a && clients.all (compare (instantiate a (.var 0)))
#guard constantOffer propFamily == some ⟨false,true⟩
#guard constantOffer (.lam ghost natTy (.var 0)) == none

-- Hidden computations must agree on both sides of the interface.
-- An offer must not be trusted independently from the conversion rules.
def delayedNat := app (lam ghost smallU natTy) natTy
#guard offer delayedNat == offer natTy
#guard compare delayedNat .duplicate
#guard result (formation (instantiate (request .duplicate) delayedNat)) == none
def delayedProp := app (lam ghost smallU propositions) natTy
#guard offer delayedProp == offer propositions
#guard compare delayedProp .move
#guard result (formation (instantiate (request .move) delayedProp)) == some .phase

-- For these two examples, forcing the same head view at the point of use
-- restores agreement. Neither is evidence for general normalization.
#guard [delayedNat, delayedProp].all fun a =>
  match Yuta.TypeView.view 16 a with
  | some h => offer a == offer h && clients.all (compare h) && clients.all (compare a)
  | none => false
end Tests.PublicUse
