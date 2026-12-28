import Yuta.Kernel.UK3.Compute
import Yuta.Kernel.UK3.Meaning

namespace UK3.Compute
open UK2

theorem agrees {b n t u w} (h : computeAt b t = .ok u) (k : computeAt n t = .ok w) : u = w :=
  Join.unique (confluence (star h) (star k)) (correct h).2 (correct k).2

#print axioms agrees
end UK3.Compute
