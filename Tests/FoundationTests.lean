import Yuta.Kernel_AcceptanceReconstruction
import Yuta.Kernel_RootReduction
import Yuta.Kernel_AdmissionCriteria
import Yuta.Surface_DerivationMinimum
import Tests.ModeRequirements
import Yuta.Kernel_ObservationPresentation
import Tests.SourceObservation
import Yuta.Kernel_OperationPolicy
import Tests.Primitive_Tests
import Tests.Four_Tests

namespace Yuta.Foundation.Tests
open Source
def beforeA := Surface.parse "a" "Spec A {}"
def beforeB := Surface.parse "a" "Spec B {}"
def sameBare : Surface.Err Bool := do
  let a ← Surface.certify Surface.build (← beforeA)
  let b ← Surface.certify Surface.build (← beforeB)
  return (Surface.Reread.same? (Four.code a.val.env.kernel)
    (Four.code b.val.env.kernel)).isSome

def after (x : Input) (text : String) : Option Bool :=
  (advance x (.append "c" text)).map fun y => (read y).isOk

#guard sameBare.toOption == some true
#guard (read beforeA).isOk && (read beforeB).isOk
#guard after beforeA "Spec C { use A; }" == some true
#guard after beforeB "Spec C { use A; }" == some false
#guard after beforeA "Spec A { data N { Z; } }" == some false
#guard after beforeB "Spec A { data N { Z; } }" == some true

def request := Surface.parse "goal"
  "Spec F { data N { Z; S(N); } fn main: N { ?x } }"
#guard ((advance request (.fill 1 0)).map fun x => (read x).isOk) == some true
#guard (advance request (.fill 1 1)).isNone

def call (x : Input) : Surface.Err String := do
  let p ← read x
  p.run "M.left" []
#guard (call (Surface.parse "x" (_root_.Tests.Four.pair "left" "right"))).toOption == some "Z"
#guard (call (Surface.parse "x" (_root_.Tests.Four.pair "right" "left"))).toOption == some "S(Z)"

#print axioms reconstructed
#print axioms term
#print axioms entry
#print axioms entries
#print axioms graphFaithful
#print axioms oneRelation
#print axioms separated
#print axioms noConstant
#print axioms Yuta.Information.faithful
#print axioms quotient_iff
#print axioms quotient_unique
#print axioms view_iff
#print axioms History.classes_eq
#print axioms enough
#print axioms lower
#print axioms irreducible
#print axioms Rules.minimal
#print axioms three
#print axioms common
#print axioms result
#print axioms Admission.minimal
#print axioms Admission.sufficient
#print axioms Modes.lowerTwo
#print axioms Modes.upperThree
#print axioms Modes.lowerThree
#print axioms Yuta.Primitive.variables_iff

open YutaUsage Modes in
example : Function.Injective (fun m =>
    (ask m (.budget 0), ask m (.budget Grant.mixed.weight),
     ask m (.budget Grant.erased.weight), ask m .marked)) :=
  Yuta.Four.recoverMode
#print axioms Link.sufficient
#print axioms Link.necessary
#print axioms Link.current
#print axioms History.test
#print axioms History.exactAdvance
#print axioms History.replay
#print axioms History.decode_iff
#print axioms Source.lowerBound
#print axioms Source.runResult
#print axioms minimalViable
#print axioms latent
#print axioms noCellLoss
section
open Yuta.Minimality
open scoped Yuta.Minimality.Facts

-- The old comparison is definitionally the order on observations.
example {C I : Type} (ok : C → Prop) (has : C → I → Prop) (c : C) :
    Least ok has c = (ok c ∧ ∀ d, ok d → ∀ i, has c i → has d i) := rfl
example : Std.IsPartialOrder (Nat → Prop) := inferInstance

-- Distinct encodings can both be least. Observational equality alone
-- cannot replace injectivity in common_iff.
example :
    let has := fun (_ : Bool) (_ : Unit) => True
    (∀ a : Bool, Least (· = a) has a) ∧
    (∀ a b : Bool, has a = has b) ∧ ¬ ∃ c, ∀ a : Bool, Least (· = a) has c := by
  refine ⟨fun _ => ⟨rfl,fun _ _ _ => id⟩,fun _ _ => rfl,?_⟩
  rintro ⟨c,h⟩
  exact Bool.false_ne_true ((h false).1.symm.trans (h true).1)

-- Removing the old least candidate can make a different candidate least.
example : Least (fun _ => True) (fun b (_ : Unit) => b = true) false ∧
    ¬ Least (· = true) (fun b (_ : Unit) => b = true) false := by
  have l : Least (fun _ => True) (fun b (_ : Unit) => b = true) false :=
    ⟨trivial,fun _ _ _ h => (Bool.false_ne_true h).elim⟩
  exact ⟨l,fun h => Bool.false_ne_true ((l.strengthen (fun _ _ => trivial)).mp h)⟩
end

#print axioms Yuta.Minimality.Least.strengthen
#print axioms Yuta.Minimality.Least.required_congr
#print axioms Yuta.Minimality.Least.facts_eq
#print axioms Yuta.Minimality.common_iff
#print axioms Yuta.Minimality.least_iff
#print axioms Yuta.Minimality.realize
#print axioms Yuta.Minimality.product
#print axioms Yuta.Minimality.alternatives
#print axioms Yuta.Minimality.exclusions
#print axioms Yuta.Minimality.distinctions
#print axioms Yuta.Minimality.observationQuotient
#print axioms Yuta.Minimality.observation
#print axioms Yuta.Minimality.exactQuotients
#print axioms Yuta.Minimality.weakest
#print axioms Yuta.Minimality.information
#print axioms Yuta.Minimality.resources
#print axioms Yuta.Minimality.context
#print axioms Yuta.Minimality.premises
#print axioms Yuta.Minimality.contextChoices
#print axioms Yuta.Minimality.leastContext_exists
#print axioms Yuta.Minimality.leastContext_sound
#print axioms Yuta.Minimality.derivation
#print axioms Yuta.Minimality.issued
#print axioms Yuta.Minimality.joint
#print axioms Yuta.Minimality.transport
#print axioms Yuta.Minimality.erasedGap
end Yuta.Foundation.Tests
