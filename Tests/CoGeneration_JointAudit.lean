import Tests.CoGeneration_Examples
import Yuta.Kernel_CoGeneration_Decode

namespace CoGeneration.Simultaneous
open Examples

-- Re-evaluate the erased programs without supplying any typing evidence.
private def store3 : Store := [.vec [true,false,true],.num 3]
private def stock (a b : Nat) : Stock := fun i => if i = 0 then a else b
#guard (execute program store3 (stock 1 3)).isSome
#guard (execute program store3 (stock 0 3)).isNone
#guard (execute program store3 (stock 1 2)).isNone
#guard (execute program [.vec [],.num 0] (stock 1 0)).isSome
#guard (execute twice store3 (stock 1 0)).isSome
#guard (execute copied store3 (stock 1 0)).isNone
#guard (execute copied store3 (stock 2 0)).isSome
#guard run (.bind producer (.bind consumer consumer2)) store3 ==
  some (.num 6,[0,1,1,1])

#print axioms Ty.wk
#print axioms Ty.inst
#print axioms Tm.typeOf
#print axioms Tm.toPlan
#print axioms Link.subst
#print axioms Link.compose
#print axioms Link.plug_compose
#print axioms Link.plan
#print axioms describe
#print axioms eliminate
end CoGeneration.Simultaneous
#print axioms CoGeneration.Simultaneous.tagged
#print axioms CoGeneration.Simultaneous.Tm.sound
#print axioms CoGeneration.Simultaneous.Plan.sound
#print axioms CoGeneration.Simultaneous.unique
#print axioms CoGeneration.Simultaneous.planUnique
#print axioms CoGeneration.Simultaneous.paidSplit
#print axioms CoGeneration.Simultaneous.allIff
#print axioms CoGeneration.Simultaneous.fundamental
#print axioms CoGeneration.Simultaneous.splitBind
#print axioms CoGeneration.Simultaneous.sameDemands
#print axioms CoGeneration.Simultaneous.rawGap
#print axioms CoGeneration.Simultaneous.Link.associativity
#print axioms CoGeneration.Simultaneous.Link.eval
#print axioms CoGeneration.Simultaneous.Link.pull
#print axioms CoGeneration.Simultaneous.Link.contracts
#print axioms CoGeneration.Simultaneous.Link.paid
#print axioms CoGeneration.Simultaneous.sigmaEq
#print axioms CoGeneration.Simultaneous.piEq
#print axioms CoGeneration.Simultaneous.represents
#print axioms CoGeneration.Simultaneous.sigmaBeta
#print axioms CoGeneration.Simultaneous.piBeta
#print axioms CoGeneration.Simultaneous.uniqueElim
#print axioms CoGeneration.Usage.priceUnique
#print axioms CoGeneration.Wiring.counts
#print axioms CoGeneration.Usage.budgets
#print axioms CoGeneration.Usage.prices
#print axioms CoGeneration.Usage.substitute
#print axioms CoGeneration.Usage.times
#print axioms CoGeneration.Usage.forced
#print axioms CoGeneration.Usage.byLength
#print axioms CoGeneration.Usage.laws
#print axioms CoGeneration.Usage.coarse
#print axioms CoGeneration.Usage.orderLoss
#print axioms CoGeneration.Usage.noScalar
#print axioms CoGeneration.Usage.matrix
#print axioms CoGeneration.Usage.uniform
#print axioms CoGeneration.Simultaneous.Examples.threshold
#print axioms CoGeneration.Simultaneous.Examples.exactRun
#print axioms CoGeneration.Simultaneous.Examples.different
#print axioms CoGeneration.Simultaneous.Examples.noConstant
#print axioms CoGeneration.Simultaneous.Examples.typeGap
#print axioms CoGeneration.Simultaneous.Examples.dag
#print axioms CoGeneration.Simultaneous.Examples.erasedIndex
