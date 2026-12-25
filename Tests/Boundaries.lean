import Tests.Sigma

/-! M0-H06–M0-H10 regression checks, including the original contract before
    and after the two reductions. -/
namespace Tests.Boundaries
open Yuta Yuta.Check Yuta.Expr Tests.Sigma

-- Two one-step reductions of the *test language*, on values only.
-- Substitution for the inner component crosses the outer component binder.
def openPair (body x y : Expr) :=
  instantiate (instantiate body (rename Nat.succ y)) x

-- M0-H06. A captured linear formal is replaced by a reusable actual.
def contract (k : Usage) := arr live natTy (pi k live natTy natTy)
def captureX := lam live natTy (.var 1)
def betaBefore := lam live natTy (app (lam lin natTy captureX) (.var 0))
def betaAfter := lam live natTy (instantiate captureX (.var 0))
def fields := sigma lin live natTy natTy
def captureFirst := lam live natTy (.var 2)
def splitBefore := lam live natTy
  (unpack (pair fields (.var 0) (.var 0)) captureFirst)
def splitAfter := lam live natTy (openPair captureFirst (.var 0) (.var 0))
#guard betaAfter == splitAfter
#guard result (check .run betaBefore (contract .linear)) == none
#guard result (check .run splitBefore (contract .linear)) == none
#guard result (check .run betaAfter (contract .linear)) == none
#guard result (check .run splitAfter (contract .linear)) == none
#guard result (check .run betaBefore (contract .unrestricted)) == some .mismatch
#guard result (check .run splitAfter (contract .unrestricted)) == none
#guard result (check .run splitBefore (contract .unrestricted)) == some .mismatch

-- With a genuinely linear caller variable, the original contract survives.
def linearContract := arr lin natTy (pi .linear live natTy natTy)
#guard result (check .run (lam lin natTy (app (lam lin natTy captureX) (.var 0)))
  linearContract) == none
#guard result (check .run (lam lin natTy (instantiate captureX (.var 0)))
  linearContract) == none

-- M0-H07. Use a fresh caller variable of each mode, always under a binder.
def idBefore (b : Binder) := lam b natTy (app (lam b natTy (.var 0)) (.var 0))
def idAfter (b : Binder) := lam b natTy (instantiate (.var 0) (.var 0))
#guard [lin, live, token].all fun b =>
  let pos := if b == token then Position.proof else Position.run
  [idBefore b, idAfter b].all fun t => result (check pos t (arr b natTy natTy)) == none

-- Both fields are free variables of the caller. Swap their order on opening.
def transfer (b : Binder) (reduce : Bool) :=
  let ty := sigma b b natTy natTy
  let body := pair ty (.var 0) (.var 1)
  lam b natTy (lam b natTy (if reduce then openPair body (.var 1) (.var 0)
    else unpack (pair ty (.var 1) (.var 0)) body))
def transferTy (b : Binder) := arr b natTy
  (pi b.usage b natTy (sigma b b natTy natTy))
#guard [lin, live, token].all fun b =>
  [false, true].all fun r => result (check .run (transfer b r) (transferTy b)) == none
#guard transfer lin true == lam lin natTy (lam lin natTy (pair two (.var 0) (.var 1)))

-- Illegal identification of two distinct linear inputs must not typecheck.
def alias (b : Binder) := lam b natTy (lam b natTy
  (openPair (pair (sigma b b natTy natTy) (.var 0) (.var 1)) (.var 1) (.var 1)))
#guard [lin, token].all fun b => result (check .run (alias b) (transferTy b)) == some .usage

-- Repacking F(n) crosses the two unpack binders, including the occurrence
-- of F inside the annotation. Test both a live and an erased linear field.
def repackStep (s : Binder) (reduce : Bool) :=
  let body := pair (pkg 4 live s) (.var 1) (.var 0)
  let packed := pair (pkg 2 live s) (.var 1) (.var 0)
  wrap (lam live natTy (lam s (atN 1 0) (if reduce then
    openPair body (.var 1) (.var 0) else unpack packed body)))
#guard [lin, token].all fun s =>
  repackStep s true == store live s &&
  [false, true].all fun r => result (check .run (repackStep s r) (storeTy live s)) == none

-- M0-H08. A prospective conversion that identifies (λ n. Nat) n with Nat
-- cannot be added only at the final type comparison.
def redexTy := app fixed (.var 0)
def beforeTy := arr ghost natTy (arr live redexTy natTy)
def afterTy := arr ghost natTy (arr live (instantiate natTy (.var 0)) natTy)
#guard result (formation beforeTy) == none
#guard result (formation afterTy) == none
#guard result (formation (arr ghost natTy (arr lin redexTy natTy))) == none
#guard result (check .run (store ghost lin) (storeTy live lin)) == some .mismatch
#guard result (check .run (store live token) (storeTy live lin)) == some .mismatch

-- A hidden universe is rejected just like an exposed sort.
def hiddenType := app (lam ghost natTy (.sort (.type 0))) (.var 0)
def exposedType := instantiate (.sort (.type 0)) (.var 0)
#guard result (formation (arr ghost natTy (arr lin hiddenType natTy))) == some .phase
#guard result (formation (arr ghost natTy (arr lin exposedType natTy))) == some .phase
#guard result (formation (arr ghost natTy (arr ghost exposedType natTy))) == none

-- M0-H09. Two distinct proofs of ∀ P : Prop, P ⊸ P. The second goes through
-- another identity. Both are checked before any field is erased.
def propId := arr ghost (.sort .prop) (arr token (.var 0) (.var 1))
def witnessA := lam ghost (.sort .prop) (lam token (.var 0) (.var 0))
def witnessB := lam ghost (.sort .prop) (lam token (.var 0)
  (app (lam token (.var 1) (.var 0)) (.var 0)))
def certified := sigma live token natTy propId
def certify (proof : Expr) := lam live natTy (pair certified (.var 0) proof)
#guard witnessA != witnessB
#guard [witnessA, witnessB].all fun w =>
  result (check .proof w propId) == none &&
  result (check .run (certify w) (arr live natTy certified)) == none
#guard result (check .run (certify natTy) (arr live natTy certified)) == some .phase

-- A deliberately tiny field-erasure model for the checked straight-line
-- bodies above. Record reads as well as returned values. Do not evaluate
-- proof syntax; unsupported live fields fail instead of being ignored.
def projectRun (env : List Nat) : Expr → Option (List Nat × List Nat)
  | .var i => do return ([← env[i]?], [i])
  | .pair (.sigma b s ..) x y => do
    let (a, l) ← if b.phase == .erase then some ([], []) else projectRun env x
    let (c, r) ← if s.phase == .erase then some ([], []) else projectRun env y
    return (a ++ c, l ++ r)
  | _ => none

def runAt (n : Nat) : Expr → Option (List Nat × List Nat)
  | .lam _ _ t => projectRun [n] t
  | _ => none
#guard projectRun [7, 8] (pair two (.var 0) (.var 1)) == some ([7,8],[0,1])
#guard projectRun [7, 8] (pair two (.var 1) (.var 0)) == some ([8,7],[1,0])
theorem same_projection (n : Nat) :
    runAt n (certify witnessA) = some ([n],[0]) ∧
    runAt n (certify witnessB) = some ([n],[0]) := by
  constructor <;> rfl

-- M0-H10. F is an abstract Own supplied by the caller. No constructor of
-- Own(p) is in scope. Its sole input is an erased linear assumption.
#guard result (check .run (store live token) (storeTy live token)) == none
#guard result (check .run (repack live token) (repackTy live token)) == none
#guard result (check .run (mixed token) (mixedTy token)) == some .mismatch
#guard result (check .run (project live token (.var 1)) (toNat live token)) == some .usage
def forge := wrap (lam live natTy (pair (pkg 1 live token) (.var 0) (.var 0)))
#guard result (check .run forge (wrapTy (arr live natTy (pkg 1 live token)))) == some .mismatch

def clone := wrap (lam live natTy (lam token (atN 1 0)
  (pair (sigma lin lin (pkg 2 live token) (pkg 3 live token))
    (pair (pkg 2 live token) (.var 1) (.var 0))
    (pair (pkg 2 live token) (.var 1) (.var 0)))))
def cloneTy := wrapTy (arr live natTy (arr token (atN 1 0)
  (sigma lin lin (pkg 2 live token) (pkg 3 live token))))
#guard result (check .run clone cloneTy) == some .usage

-- Negative control for the ownership interpretation. An issuer supplying
-- *two* tokens for p enables two packages. The kernel cannot ensure initial
-- uniqueness from linear consumption alone.
def issuedTwice := wrap (lam live natTy (lam token (atN 1 0) (lam token (atN 2 1)
  (pair (sigma lin lin (pkg 3 live token) (pkg 4 live token))
    (pair (pkg 3 live token) (.var 2) (.var 1))
    (pair (pkg 3 live token) (.var 2) (.var 0))))))
def issuedTwiceTy := wrapTy (arr live natTy (arr token (atN 1 0)
  (pi .linear token (atN 2 1)
    (sigma lin lin (pkg 3 live token) (pkg 4 live token)))))
#guard result (check .run issuedTwice issuedTwiceTy) == none
end Tests.Boundaries
