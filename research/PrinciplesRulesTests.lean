import research.PrinciplesRulesRebuild
import research.PrinciplesRulesKernel
import research.PrinciplesRulesAdmission
import research.PrinciplesRulesModes
import research.PrinciplesRulesPresentation
import research.PrinciplesRulesSource
import research.PrinciplesRulesOperations
import research.PrinciplesPrimitiveTests
import research.PrinciplesDeriveTests

namespace Yuta.Foundation.Tests
open Source
def beforeA := Surface.parse "a" "Library A {}"
def beforeB := Surface.parse "a" "Library B {}"
def sameBare : Surface.Err Bool := do
  let a ← Surface.certify Surface.build (← beforeA)
  let b ← Surface.certify Surface.build (← beforeB)
  return (Surface.Reread.same? (Four.code a.val.world.env.kernel)
    (Four.code b.val.world.env.kernel)).isSome

def after (x : Input) (text : String) : Option Bool :=
  (advance x (.append "c" text)).map fun y => (read y).isOk

#guard sameBare.toOption == some true
#guard (read beforeA).isOk && (read beforeB).isOk
#guard after beforeA "Library C { use A; }" == some true
#guard after beforeB "Library C { use A; }" == some false
#guard after beforeA "Library A { data N { Z; } }" == some false
#guard after beforeB "Library A { data N { Z; } }" == some true

def request := Surface.parse "goal"
  "Library F { data N { Z; S(N); } fn main: N { ?x } }"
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
#print axioms Modes.upperFour
#print axioms Link.sufficient
#print axioms Link.necessary
#print axioms Link.current
#print axioms Source.exactHistory
#print axioms Source.lowerBound
#print axioms Source.runResult
#print axioms minimalViable
#print axioms latent
#print axioms noCellLoss
end Yuta.Foundation.Tests
