import Tests.Axes

/-! M0-H16–M0-H21. The baseline uses the actual kernel. Variants of the
    executable rules are isolated in research/scripts/compare.py. -/
namespace Tests.Architecture
open Yuta Yuta.Expr Yuta.Check Tests.Sigma Tests.Axes Tests.Boundaries

def smallU := Expr.sort (.type 0)
def propositions := Expr.sort .prop

-- M0-H16. Keep the dependency and erase both binders in each version.
def abstractId (s : Expr) := arr ghost s (arr token (.var 0) (.var 1))
def idAt (s : Expr) := lam ghost s (lam token (.var 0) (.var 0))
#guard (formation (abstractId propositions)).toOption == some .prop
#guard (formation (abstractId smallU)).toOption == some (.type 1)
#guard ok (check .proof (idAt propositions) (abstractId propositions))
#guard ok (check .proof (idAt smallU) (abstractId smallU))

-- Formation before and after specializing an execution binder with Prop.
-- Both Prop and Nat have type Type₀. This is a regression for the original
-- specialization counterexample. Both sides must reject Prop.
def endo := arr lin (.var 0) (.var 1)
def specialize (a : Expr) := app (lam dataParam smallU endo) a
#guard ok (formation (specialize natTy))
#guard ok (formation (instantiate endo natTy))
#guard result (formation (specialize propositions)) == some .phase
#guard result (formation (instantiate endo propositions)) == some .phase

-- M0-H17. Use an arbitrary mathematical assumption twice via a supplied lemma:
-- ∀ P, (P → P → P) → P → P. The type has no linear resource parameters.
def combine := arr ghost (.var 0) (arr ghost (.var 1) (.var 2))
def twiceTy := arr ghost propositions (arr ghost combine (arr ghost (.var 1) (.var 2)))
def twice := lam ghost propositions (lam ghost combine (lam ghost (.var 1)
  (app (app (.var 1) (.var 0)) (.var 0))))
def discardTy := arr ghost propositions (arr ghost (.var 0) (arr live natTy natTy))
def discardFact := lam ghost propositions (lam ghost (.var 0) (lam live natTy (.var 0)))
#guard ok (check .proof twice twiceTy)
#guard ok (check .run discardFact discardTy)

-- M0-H18. Compare an abstract proposition and an abstract small type as
-- carriers for a capability. The two outputs are both linear.
def copies (b : Binder) := sigma b b (.var 1) (.var 2)
def carrier (s : Expr) := if s == smallU then dataParam else ghost
def copyTy (s : Expr) (input output : Binder) := arr (carrier s) s
  (arr input (.var 0) (copies output))
def copyTerm (s : Expr) (input output : Binder) := lam (carrier s) s
  (lam input (.var 0) (pair (copies output) (.var 0) (.var 0)))
def viaLemma := lam ghost propositions (lam token (.var 0)
  (app (app (copyTerm propositions ghost token) (.var 1)) (.var 0)))
def smuggleTy (s : Expr) := arr ghost s (arr live natTy (arr token (.var 1)
  (sigma ghost live (.var 2) natTy)))
def smuggle (s : Expr) := lam ghost s (lam live natTy (lam token (.var 1)
  (pair (sigma ghost live (.var 2) natTy) (.var 0) (.var 1))))
#guard [propositions, smallU].all fun s =>
  result (check .run (copyTerm s token token) (copyTy s token token)) == some .usage
#guard ok (check .run (copyTerm propositions ghost token) (copyTy propositions ghost token))
#guard result (check .run (copyTerm smallU ghost token) (copyTy smallU ghost token)) == some .reuse
#guard result (check .run viaLemma (copyTy propositions token token)) == some .capture
#guard result (check .run (smuggle propositions) (smuggleTy propositions)) == some .capture
#guard ok (check .run (repack live token) (repackTy live token))

-- M0-H19. Keep the proof obligation separate from runtime permission.
inductive Count where
  | none | once | any
  deriving DecidableEq
def runtime (b : Binder) : Count :=
  if b.phase == .erase then .none else if b.usage == .linear then .once else .any
def code (b : Binder) := (b.usage, runtime b)
def decode : Usage × Count → Option Binder
  | (.linear, .none) => some token
  | (.unrestricted, .none) => some ghost
  | (.linear, .once) => some lin
  | (.unrestricted, .any) => some live
  | _ => none
theorem roundTrip (b : Binder) (plain : b.requires = {}) : decode (code b) = some b := by
  obtain ⟨p,u,r⟩ := b
  change r = _ at plain
  subst r
  cases p <;> cases u <;> rfl

theorem runtime_insufficient :
    ¬ ∃ f : Count → Bool, ∀ b, f (runtime b) = discard b := by
  rintro ⟨f,h⟩
  have a : f .none = true := h ghost
  have b : f .none = false := h token
  rw [a] at b
  contradiction

-- M0-H20. An immutable snapshot can be repeated while the actual resource
-- is moved once. A linear input may also be consumed by an operation
-- returning Nat: substituting that operation into a type is a separate issue.
#guard ok (check .run (repack ghost lin) (repackTy ghost lin))
#guard result (formation (dependent lin)) == some .linearAccess
#guard result (check .run (project ghost lin (.var 1)) (toNat ghost lin)) ==
  some .erasedAccess

-- A consuming operation used inside a type: F (take h). Context under F:
-- take is a one-shot operation and h a linear Nat.
def operation := pi .linear lin natTy natTy
def useInType (body : Expr) := wrapTy (arr lin operation (arr lin natTy body))
def rawIndex := atN 3 0
def computeIndex := instantiate rawIndex (app (.var 1) (.var 0))
#guard computeIndex == app (.var 2) (app (.var 1) (.var 0))
def snapshotOnly := useInType (atN 2 0)
def computedOnly := useInType computeIndex
#guard result (formation computedOnly) == some .linearAccess

-- A dependent wrapper whose visible shape is correct in both policies.
-- A : Type₀ instantiates a runtime binder, P : Prop is always erased.
def processTy := wrapTy (arr ghost natTy (arr lin (atN 1 0) (atN 2 1)))
def processValue := wrap (lam ghost natTy (lam lin (atN 1 0) (.var 0)))
#guard ok (check .run processValue processTy)

-- M0-H21. Count permissions for a capability in one execution path.
inductive Discipline where
  | exact | affine | relevant | free
  deriving DecidableEq
def accepts : Discipline → Nat → Bool
  | .exact, n => n == 1
  | .affine, n => n <= 1
  | .relevant, n => 0 < n
  | .free, _ => true
def byUsage : Usage → Discipline
  | .linear => .exact
  | .unrestricted => .free

theorem noImplicitAffine (u : Usage) :
    ¬ (accepts (byUsage u) 0 = true ∧ accepts (byUsage u) 2 = false) := by
  cases u <;> decide

-- If unused tickets admit an explicit cancellation, exact use can encode
-- at-most-once on each finite path. The cancellation consumes one token.
theorem explicitCancel (n : Nat) :
    accepts .affine n = accepts .exact (n + if n = 0 then 1 else 0) := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

-- H16b. A blanket ban on Prop as a Type₀ argument also blocks uses
-- that do not put their argument in a runtime binder. Recheck the body
-- after instantiation as a reference oracle for this one-redex fragment.
def phantom := natTy
def keepsGhost := arr token (.var 0) (.var 1)
def bodyOk (b : Binder) (body a : Expr) :=
  ok (formation (app (lam b smallU body) a)) &&
  ok (formation (instantiate body a))
#guard bodyOk dataParam endo natTy && [phantom, keepsGhost].all fun t => bodyOk ghost t natTy
#guard !bodyOk dataParam endo propositions
#guard bodyOk ghost phantom propositions
#guard bodyOk ghost keepsGhost propositions

-- Explicitly consuming a linear ticket by invoking a supplied operation
-- works for both commit and cancel. Without either operation it cannot
-- silently be dropped. An issuer must supply the meaning of cancel.
def action := arr token (.var 0) natTy
def finish (which : Nat) := lam dataParam smallU (lam live action
  (lam live (rename Nat.succ action) (lam token (.var 2)
    (app (.var which) (.var 0)))))
def finishTy := arr dataParam smallU (arr live action
  (arr live (rename Nat.succ action) (arr token (.var 2) natTy)))
#guard ok (check .run (finish 2) finishTy)
#guard ok (check .run (finish 1) finishTy)

-- The abstract argument T is chosen by the caller. An unqualified T
-- promises neither runtime use nor duplicability.
def inType (t : Expr) := arr ghost smallU t
def genericDupTy := inType (arr live (.var 0) (sigma lin lin (.var 1) (.var 2)))
#guard result (formation genericDupTy) == some .phase

-- M0-H20. Under F, take, h the runtime expression take h consumes both
-- linear inputs. The identity also mentions its argument as the index
-- of an unused type parameter. Raw beta puts take h in that type.
def useTwice := app (lam ghost smallU (.var 1)) rawIndex
def withCaller (t : Expr) := wrap (lam lin operation (lam lin natTy t))
def callerTy := wrapTy (arr lin operation (pi .linear lin natTy natTy))
def argumentValue := app (.var 1) (.var 0)
def beforeRaw := withCaller (app (lam lin natTy useTwice) argumentValue)
def afterRaw := withCaller (instantiate useTwice argumentValue)
#guard afterRaw == withCaller (app (lam ghost smallU
  (app (.var 2) (.var 1))) computeIndex)
#guard result (check .run beforeRaw callerTy) == some .linearAccess
#guard result (check .run afterRaw callerTy) == some .linearAccess

-- The same issue crosses a family boundary. A client takes an actual
-- F(n) at runtime. A public signature Nat → Type₀ also admits const Prop.
def propFamily := lam ghost natTy propositions
def specializedClient (f : Expr) :=
  arr ghost natTy (arr lin (app f (.var 0)) (app f (.var 1)))
#guard ok (check .index propFamily family)
#guard result (check .run (app processValue propFamily) (specializedClient propFamily)) == some .phase
#guard result (formation (arr ghost natTy (arr lin propositions propositions))) == some .phase

-- Relevant: no existing usage admits repeated use and rules out zero.
theorem noImplicitRelevant (u : Usage) :
    ¬ (accepts (byUsage u) 0 = false ∧ accepts (byUsage u) 2 = true) := by
  cases u <;> decide

end Tests.Architecture
