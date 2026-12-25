import Tests.PublicUse

namespace Tests.Specialization
open Yuta Yuta.Expr Yuta.Check Tests.Sigma Tests.Architecture Tests.Axes Tests.PublicUse

def shared : Binder := { dataParam with requires := ⟨true,true⟩ }
def ghostShared : Binder := { ghost with requires := ⟨false,true⟩ }
def parameter : Need → Binder
  | .phantom | .erased => ghost
  | .move => dataParam
  | .duplicate => shared

-- Compare the actual application rule with the fully instantiated
-- signature. Unknown errors and resource exhaustion never count as agreement.
def agree (a : Expr) (n : Need) :=
  let expected := formation (instantiate (request n) a)
  let actual := formation (app (lam (parameter n) smallU (request n)) a)
  match actual, expected with
  | .ok u, .ok v => u == v
  | .error .phase, .error .phase | .error .reuse, .error .reuse => true
  | _, _ => false

#guard (providers ++ [delayedNat, delayedProp]).all fun a => clients.all (agree a)
-- The original unqualified M0-H16 lambda itself lacks the premise.
#guard result (formation (app (lam ghost smallU endo) propositions)) == some .phase
#guard result (formation (arr dataParam natTy natTy)) == some .expectedProvider
#guard result (formation (arr dataParam propositions natTy)) == some .expectedProvider
#guard result (formation (arr ghost smallU (arr lin (arr ghost natTy (.var 1)) natTy))) == some .phase

-- A closed client checks without a representation. Type arguments remain
-- erased even when their inhabitants are used at runtime.
def dupBody := lam live (.var 0) (pair (sigma lin lin (.var 1) (.var 2)) (.var 0) (.var 0))
def dup := lam shared smallU dupBody
def dupTy := arr shared smallU (request .duplicate)
#guard ok (check .run dup dupTy)
#guard result (check .run (lam dataParam smallU dupBody)
  (arr dataParam smallU (request .duplicate))) == some .reuse
#guard result (check .run dup (arr dataParam smallU endo)) == some .mismatch
#guard [natTy, fnTy .unrestricted, bundle ghost].all fun a =>
  ok (check .run (app dup a) (instantiate (request .duplicate) a)) &&
  ok (check .run (instantiate dupBody a) (instantiate (request .duplicate) a))
-- Use a type-building client to avoid an earlier rejection of the expected type.
def ask (b : Binder) (x : Expr) := app (lam b smallU natTy) x
#guard [two, fnTy .linear, bundle token].all fun a =>
  ok (formation (ask dataParam a)) && result (formation (ask shared a)) == some .reuse
#guard ok (formation (ask ghostShared propositions))
#guard result (formation (ask ghostShared two)) == some .reuse
#guard result (formation (ask dataParam delayedProp)) == some .phase

-- Distinct binders of the same sort cannot lend guarantees to each other.
def pass (b : Binder) (i : Nat) := arr shared smallU (arr b smallU (ask shared (.var i)))
#guard ok (formation (pass dataParam 1))
#guard result (formation (pass dataParam 0)) == some .reuse
#guard result (formation (pass ghost 0)) == some .phase
#guard ok (formation (arr shared smallU (ask dataParam (.var 0))))

-- The consumer ignores its parameter. Only the contract can reject a
-- provider, even if application would throw away the entire family.
def askF (b : Binder) (f : Expr) := app (lam b family natTy) f
#guard ok (formation (askF dataParam fixed))
#guard ok (formation (askF ghost propFamily))
#guard result (formation (askF dataParam propFamily)) == some .phase
#guard result (formation (askF shared (lam ghost natTy two))) == some .reuse
def relay (b : Binder) (f : Expr) := arr b family (askF dataParam f)
#guard ok (formation (relay shared (.var 0)))
#guard result (formation (relay ghost (.var 0))) == some .phase
def etaF := lam ghost natTy (app (.var 1) (.var 0))
#guard ok (formation (relay dataParam etaF))
#guard result (formation (relay ghost etaF)) == some .phase
-- A genuinely indexed family is checked in an open context, without
-- evaluating it at a distinguished index or knowing F's representation.
def indexed := lam ghost natTy (sigma live lin natTy (app (.var 2) (.var 1)))
#guard ok (formation (relay dataParam indexed))
#guard result (formation (arr dataParam family (askF shared indexed))) == some .reuse

-- The identity on types cannot promise a value for an arbitrary type.
-- Its domain must itself require one. A constant family needs no such premise.
def acceptsFamily (b : Binder) (f : Expr) :=
  formation (app (lam dataParam (arr b smallU smallU) natTy) f)
#guard result (acceptsFamily ghost (lam ghost smallU (.var 0))) == some .phase
#guard ok (acceptsFamily dataParam (lam dataParam smallU (.var 0)))
#guard ok (acceptsFamily ghost (lam ghost smallU natTy))
#guard result (acceptsFamily ghost (lam ghost smallU delayedProp)) == some .phase

-- Both existential components enforce their promises on introduction.
def package := sigma dataParam shared smallU smallU
#guard ok (check .index (pair package two natTy) package)
#guard result (check .index (pair package propositions natTy) package) == some .phase
#guard result (check .index (pair package two two) package) == some .reuse
#guard ok (formation (unpack (pair package two natTy) (ask shared (.var 0))))
#guard result (formation (unpack (pair package two natTy) (ask shared (.var 1)))) == some .reuse

-- An erased *transfer* differs from merely returning a variable. With
-- no guarantee on A, the inner application may switch to index position.
def transferProof := lam token (.var 0) (app (lam token (.var 1) (.var 0)) (.var 0))
def forward (b : Binder) (a : Expr) := check .proof
  (app (lam b smallU transferProof) a) (instantiate keepsGhost a)
#guard result (forward ghost propositions) == some .unstablePosition
#guard result (forward dataParam propositions) == some .phase
#guard result (check .proof (instantiate transferProof propositions)
  (instantiate keepsGhost propositions)) == some .linearAccess
#guard ok (forward dataParam two)
#guard ok (check .proof (instantiate transferProof two) (instantiate keepsGhost two))
#guard ok (check .proof (app (idAt smallU) propositions) (instantiate keepsGhost propositions))
#guard ok (check .proof (lam ghost propositions transferProof) (abstractId propositions))

-- The type parameter and therefore the public Pi must carry the same
-- condition. Strengthening the requirement changes the interface.
def moveBody := lam lin (.var 0) (.var 0)
#guard ok (check .run (lam dataParam smallU moveBody) (arr dataParam smallU endo))
#guard result (check .run (lam shared smallU moveBody) (arr dataParam smallU endo)) == some .mismatch
#guard ok (check .run (app (lam dataParam smallU moveBody) two) (instantiate endo two))

end Tests.Specialization
