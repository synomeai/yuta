import Tests.SourceProof.Approval
import Tests.SourceProof.SingleWorld
import Yuta.Kernel.OneContext.Walk
import Yuta.Kernel.Parameters.Decide

set_option pp.fullNames true
set_option pp.explicit true
#check @Surface.accepted
#print axioms Surface.accepted
#check @Surface.Reread.acceptedWith
#print axioms Surface.Reread.acceptedWith
#check @Surface.Reread.acceptedSingle
#print axioms Surface.Reread.acceptedSingle
#check @OneContext.push_iff
#print axioms OneContext.push_iff
#check @OneContext.termR
#print axioms OneContext.termR
