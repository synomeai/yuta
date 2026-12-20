import Candidate
import Tests.ConvertPi
import Tests.ConvertSigma
import Tests.Ownership
import Tests.ProofSharing
import Tests.Simulation

namespace Tests.ConvertCheck
open Yuta Yuta.Pilot Yuta.Pilot.Checker Yuta.Pilot.Examples Tests.Candidate
open Tests.Elaborate (aliasOf latent through ignore consumeFn polymorphic openIt packTy linearType)

def accepted (c : Code) (fuel := 32) := (R4.Check.check fuel c).isOk
def rejects (c : Code) (why : Error) (fuel := 32) := match R4.Check.check fuel c with
  | .error err => err == why
  | _ => false
def output (c : Code) (expected : Option Expr) := match R4.Check.project 32 c with
  | .ok (_,v) => v == expected
  | _ => false
def agrees (c : Code) := match project 32 c, R4.Check.project 32 c with
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _,_ => false

-- Same raw input and exactly the type of the R4a hand proof.
#guard fails latent .mismatch
#guard Tests.Elaborate.rejects latent .conversionRequired
#guard accepted latent
#guard (R4.Check.verify 32 latent fn1).isOk
#guard !(R4.Check.verify 32 latent fn).isOk
#guard !(R4.Check.verify 32 latent (.pi .linear lin .nat .nat)).isOk
#guard !(R4.Check.verify 32 latent (.pi .unrestricted lin .nat fn)).isOk
#guard !(R4.Check.verify 32 latent (.var 0)).isOk
#guard output latent (some (.lam live n (.app ident (.var 0))))
theorem autoLatent : R4.Valid [] (raw latent) (raw fn1) :=
  R4.Check.verify_sound (fuel := 32) (c := latent) (expected := fn1) rfl

-- Synthesis preserves the original result alias. Checking against an
-- explicit target may convert the body before closing its lambda.
theorem inferredLatent : R4.Valid [] (raw latent) (.pi .unrestricted lin n Gate.A) :=
  R4.Check.check_sound (fuel := 32) (code := latent) rfl

theorem compiledLatent : R4.Projected [] (raw latent) (.lam live n (.app ident (.var 0))) :=
  (R4.Check.project_sound (fuel := 32) (code := latent)
    (a := .pi .unrestricted lin n Gate.A) (by rfl)).2

-- A function supplied by the context cannot be rebuilt under a binder.
def aliasResult := Code.pi .unrestricted lin .nat wrapped
def higher (f : Code) := Code.app (.lam .unrestricted lin fn1 (.var 0)) f
#guard accepted (higher latent)
#guard rejects (.lam .unrestricted lin aliasResult (higher (.var 0))) .conversionRequired
#guard !((R4.Check.compareTypes 32 (raw aliasResult) (raw fn1)).isOk)
#guard (R4.Check.compareTypes 0 (raw wrapped) (raw wrapped)).isOk
#guard !(R4.Check.compareTypes 0 (raw wrapped) n).isOk

-- Head exposure is needed separately for a sort, a function and a package.
def aliasSort := Code.app (.lam .unrestricted idx (.sort (.type 1)) (.var 0)) small
def sortUse := Code.lam .unrestricted dataArg aliasSort (.lam .unrestricted lin (.var 0) (.var 0))
def fnUse := Code.lam .unrestricted lin (aliasOf fn1) (.lam .linear lin .nat
  (.app (.var 1) (.var 0)))
def sigmaUse := Code.lam .unrestricted lin (aliasOf duo)
  (.unpack (.var 0) duo (.pair duo (.var 1) (.var 0)))
#guard accepted sortUse
#guard accepted fnUse
-- A live unrestricted parameter cannot receive a linear variable.
#guard rejects (.lam .unrestricted lin (aliasOf fn) (.lam .linear lin .nat
  (.app (.var 1) (.var 0)))) .capture
#guard accepted sigmaUse
#guard accepted needConversion
#guard rejects (consumeFn (.pi .unrestricted live wrapped wrapped)) .conversionRequired
#guard rejects (.app specializeNat idN) .mismatch
#guard rejects (through (.sort .prop)) .missingFact
#guard rejects (through (.app (.lam .unrestricted ghost small .nat) .nat)) .usage
#guard rejects (through (ignore (.app id1 idN))) .mismatch
#guard rejects (through (ignore .nat)) .exhausted 0
#guard accepted (through (aliasOf wrapped))
#guard accepted (polymorphic (aliasOf fn))
#guard accepted (packTy (aliasOf fn))
#guard accepted (openIt (aliasOf fn))
#guard accepted (.unpack (.pair (.sigma live live fn fn) idN idN) (aliasOf fn) (.var 0))
#guard rejects (through (ignore (.var 0))) .unbound
#guard rejects (through (ignore idN)) .mismatch
#guard rejects (consumeFn (.pi .linear live .nat wrapped)) .mismatch
#guard rejects (consumeFn (.pi .unrestricted lin .nat wrapped)) .mismatch
#guard rejects (consumeFn (.pi .unrestricted idx .nat wrapped)) .mismatch
#guard rejects (.lam .unrestricted live (aliasOf (.pi .linear live .nat .nat)) (.var 0)) .missingFact
#guard rejects (.pair (.sigma dataArg lin small (.var 0)) (aliasOf fn) id1) .mismatch
#guard rejects (.lam .unrestricted ghost small (ignore (.var 0))) .capture
#guard output (hide lin) none
#guard output (hide ghost) (some (Conversion.oneField ident))
#guard output (send lin) none
#guard output (send ghost) (some ident)
#guard rejects Tests.Ownership.clone .usage
#guard rejects (Tests.Ownership.provider 2) .mismatch
#guard rejects (Tests.ProofSharing.applyProof .linear idx true) .missingFact

-- Even with only one retained field, the erased first type determines
-- the type of the second. Compute after substituting the first field.
def convertedBox := Code.pair box (aliasOf fn) idN
#guard output convertedBox (some (Conversion.oneField ident))
#guard accepted (.unpack convertedBox box rebuilt)
#guard rejects (.pair box (aliasOf fn) id1) .mismatch
#guard rejects (.unpack convertedBox fn (.var 0)) .mismatch

def baseline := [idN,id1,before,after,specializeNat,proofId,twice,boxed,relay,swap,
  bothFn,deep,hidden,compBefore,linearType,Tests.Ownership.issuedTwice,
  Tests.Ownership.clone,Tests.Ownership.provider 2,Tests.Ownership.provider 3,
  Tests.ProofSharing.applyProof .linear idx true,Tests.ProofSharing.applyProof .linear ghost false,
  forward dataArg,forward idx,hide ghost,hide lin,send ghost,send lin,
  .pair (.sigma live ghost fn fn) idN idN,.pair (.sigma ghost ghost fn fn) idN idN,
  .unpack bothFn duo (.pair duo (.var 0) (.var 0)),.app relay boxed,.unpack boxed box rebuilt]
#guard baseline.all agrees

def stable (c : Code) := match R4.Check.project 32 c, R4.Check.project 128 c with
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _,_ => false
#guard rejects latent .exhausted 1
#guard (baseline ++ [latent,higher latent,needConversion,sortUse,fnUse,sigmaUse,
  through (aliasOf wrapped),polymorphic (aliasOf fn),packTy (aliasOf fn),openIt (aliasOf fn)]).all stable

end Tests.ConvertCheck
