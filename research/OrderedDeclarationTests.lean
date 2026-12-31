import Lean
import research.DeclarationModel
import research.EnvironmentValidityPreservation
import research.EnvironmentNormalization

/-! Check proof terms as well as theorem statements. The abstract UK3
model is still studied separately, but must not justify the translation. -/
open Lean

run_cmd do
  let env ← getEnv
  for root in [``Yuta.Metatheory.uniqueByNames,
      ``Yuta.Metatheory.checkedStrong, ``Yuta.Decision.Total.Foundation.expandedSN,
      ``Yuta.Typing.Ordered.auditMeans, ``Yuta.Typing.Ordered.auditFundamental] do
    let mut todo := [root]
    let mut seen : NameSet := {}
    repeat
      let n :: rest := todo | break
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some i := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[i.toNat]!
      if [`research.EnvironmentFundamental, `research.RegisteredNormalization].contains mod then
        throwError "{root} still uses {n} from {mod}"
      if ![`research, `Yuta].contains mod.getRoot then continue
      let some info := env.find? n | throwError "missing {n}"
      todo := info.getUsedConstantsAsSet.toList ++ todo
    if [``Yuta.Metatheory.checkedStrong, ``Yuta.Decision.Total.Foundation.expandedSN].contains root then
      for old in [``Yuta.Metatheory.Model, ``Yuta.Metatheory.Interp, ``Yuta.Metatheory.Valid, ``Yuta.Metatheory.Means] do
        if seen.contains old then throwError "{root} still uses {old}"
    let required := if root == ``Yuta.Metatheory.uniqueByNames then
        [``Yuta.Typing.typeUnique, ``Yuta.Typing.Ordered.judges_eq_iff]
      else [``Yuta.Typing.Ordered.types, ``Yuta.Typing.Ordered.judges_eq_iff,
        ``Yuta.Typing.fundamentalMany]
    for needed in required do
      unless seen.contains needed do throwError "{root} bypasses {needed}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{root} uses {ax}"

-- A valid source family can have the name reserved for the target hole.
open Yuta.Term in
#guard match declareData {} "" ⟨[],[⟨[],[]⟩]⟩ with
  | .ok d => (Request.check ⟨[],.fam "" []⟩ d (.intro "" 0 [])).isOk
  | _ => false

namespace Yuta.Typing.Ordered
open Yuta.Term Yuta.Metatheory Expr

/-- A single signature cannot assign two incompatible universe levels to
one global. The counterexample uses an unaudited environment. -/
theorem noTotalSpecialization :
    ¬ ∃ F : Env → Sig, ∀ d g t a, Judges d g t a ↔ Types (F d) g t a := by
  rintro ⟨F,h⟩
  let x : Yuta.Term.Entry := ⟨"x",.index (.univ 0),.external⟩
  let y : Yuta.Term.Entry := ⟨"x",.index (.univ 1),.external⟩
  let d : Env := {globals := [x,y]}
  have l : Judges d [] (.global "x") (.univ 0) := .global (e := x) (i := 0) (by simp [d]) rfl
  have r : Judges d [] (.global "x") (.univ 1) := .global (e := y) (i := 1) (by simp [d]) rfl
  exact Nat.zero_ne_one (Yuta.Typing.typeUnique ((h _ _ _ _).mp l) ((h _ _ _ _).mp r)).levels

-- Different declarations with a common type still give exactly the same judgment.
example :
    let x : Yuta.Term.Entry := ⟨"x",.index (.univ 0),.external⟩
    let y : Yuta.Term.Entry := ⟨"x",.index (.univ 0),.moduleInput⟩
    let d : Env := {globals := [x,y]}
    ¬ UniqueNames d.globals ∧ Judges d = Types (asSig d) := by
  intro x y d
  refine ⟨fun h => ?_,judges_eq_iff.mpr ?_⟩
  · have bad := congrArg Yuta.Term.Entry.source (h x (by simp [d]) y (by simp [d]) rfl)
    contradiction
  · intro e he f hf _
    simp [d] at he hf
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> exact .refl _

#print axioms auditTyping
#print axioms uniqueByNames
#print axioms judges_eq_iff
#print axioms noTotalSpecialization
end Yuta.Typing.Ordered
