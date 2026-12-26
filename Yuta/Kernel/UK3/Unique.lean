import Yuta.Kernel.UK3.Reduction
import Yuta.Kernel.UK2.Normalization

namespace UK3
open UK2

theorem uniqueReplay {d a t} (x y : Replay d a t) : x.term = y.term :=
  x.toNormalForm.unique y.toNormalForm

-- Only the expanded source is checked here. The target check in Replay
-- remains useful for its independent usage and implementation checks.
theorem replayDerivation {d a t} (x : Replay d a t) :
    Judges {d with globals := []} [] x.term (expanded d a) :=
  checkedMulti x.original x.reached

theorem checkedNorm {d q t u n} (ok : Request.check q d t = .ok ()) (runOk : computeAt n t = .ok u) :
    Judges d q.ctx u q.expected := checkedMulti ok (Compute.star runOk)

#print axioms uniqueReplay
#print axioms checkedNorm
#print axioms replayDerivation
end UK3
