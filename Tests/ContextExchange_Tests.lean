import Yuta.Kernel_Information
import Yuta.Kernel_SharedRequirements
import Yuta.Surface_ContextExchange_Replay
import Yuta.Surface_ContextExchange_Bridge
import Yuta.Surface_ContextExchange_Mixed
import Yuta.Surface_ContextExchange_Boundary
import Yuta.Surface_ContextExchange_Resources
import Yuta.Surface_ContextExchange_Finite
import Yuta.Surface_ContextExchange_Join

namespace Yuta.ContextExchange

/-- Circular rules alone do not manufacture a counterexample. -/
def cycle (seed : Bool) : Finite.Table Bool where
  facts := [false,true]
  full := by intro x; cases x <;> decide
  rules := [([false],true),([true],false)] ++ if seed then [([],false)] else []
  ok := (!·)

#guard Finite.check (cycle false)
#guard !Finite.check (cycle true)
#guard Join.check Join.xorT Join.xorT
#guard !Join.check Join.xorT Join.orT

#print axioms Replay.exactCache
#print axioms Replay.retained
#print axioms Replay.kernel
#print axioms Replay.circular
#print axioms Compatible.observe
#print axioms witness
#print axioms local_iff
#print axioms every
#print axioms compose
#print axioms transfer
#print axioms trans
#print axioms Yuta.Information.faithful
#print axioms largest_iff
#print axioms unary
#print axioms infinite
#print axioms Join.noLargest
#print axioms Join.correct
#print axioms Join.gap
#print axioms Fibres.nested
#print axioms Fibres.gap
#print axioms Resources.legalClients
#print axioms Resources.kernelGap
#print axioms Resources.distinguishes
#print axioms Yuta.Decision.Sharing.linearOne
#print axioms Resources.sameValue
#print axioms Mixed.exactMixed
#print axioms Mixed.jointGap
#print axioms Finite.compiled
#print axioms Bridge.recoversInclusion
end Yuta.ContextExchange
