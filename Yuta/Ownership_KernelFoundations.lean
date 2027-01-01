import Yuta.Kernel_AliasIndependence
import Yuta.Kernel_DependentClients
import Yuta.Ownership_ParameterSafety

/-! 新しい論理核の設計根拠。型を表示して前提も確認する。
このモジュールは研究側だけで読み込む。核に新しい定義や公理を加えない。
参照先は Yuta/Kernel6/foundations.md。 -/

section
open AliasSafety AliasSafety.Independence
#check AliasSafety.minimal
#check factor
#check anyLocal
#check policyCriterion
#check borrowEnd
#check writerCriterion
#check sharedWrite
#check conservation
#check affine
#check linearIff
#check leak
#print axioms AliasSafety.Independence.anyLocal
end

section
open Yuta.ResourceClients
#check classify
#check finiteIff
#check infiniteSupply
#check Erasure.separateExact
#check Erasure.minimal
#check Erasure.noMenu
#check Dependent.typedSubst
#check Dependent.compileOK
#check Dependent.commute
#check Dependent.necessary
#check Dependent.stable
#check Dependent.operational
#check Dependent.lowerBound
#check Dependent.targetOnly
#check Dependent.lostAfterCompile
#print axioms Dependent.operational
end

section
open Yuta
#check ResourceSemantics.stableCopy
#check GrantObservation.seven
#check ContractBasis.representable
#check ParameterSafety.kernelReplacement
#check ParameterSafety.kernelFunction
#check CopyDrop.Wiring
#check CopyDrop.hidden
#check CopyDrop.generatedCounts
#check CopyDrop.balanceGenerated
#check ResourceBalance.Flow.repeatable
#check ClosureBalance.Funded
#check ClosureBalance.copyableChoice
#check Composition.temporalSpatial
#check Composition.openGap
#check Composition.ambiguity
#check ParameterSafety.available
#print axioms ParameterSafety.available
#check ParameterSafety.atom
#check ParameterSafety.distribute
#check ParameterSafety.admissible
#check ParameterSafety.substitution
#check ParameterSafety.unitCriterion
#check ParameterSafety.minimal
#check ParameterSafety.copyAlone
#check ParameterSafety.sharedFuel
#check ParameterSafety.reusableOnly
#check ParameterSafety.freshAll
#check ParameterSafety.noFixedProfile
#print axioms ParameterSafety.kernelReplacement
#print axioms ParameterSafety.unitCriterion
end
