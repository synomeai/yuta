import Tests.SourceProof.Approval
import Tests.SourceProof.SingleWorld
import Yuta.Kernel.Walk
import Yuta.Kernel.Decide

set_option pp.fullNames true
set_option pp.explicit true
#check @Surface.accepted
#print axioms Surface.accepted
#check @Surface.Reread.acceptedWith
#print axioms Surface.Reread.acceptedWith
#check @Surface.Reread.acceptedSingle
#print axioms Surface.Reread.acceptedSingle
#check @Yuta.Admission.push_iff
#print axioms Yuta.Admission.push_iff
#check @Yuta.Admission.termR
#print axioms Yuta.Admission.termR
