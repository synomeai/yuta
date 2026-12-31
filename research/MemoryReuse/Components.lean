import research.MemoryReuse.Complete
import research.MemoryReuse.LinkedOwnership
namespace Yuta.Memory.Complete
open Yuta.Term Yuta.Admission
open Surface (Kernel)
theorem components {p out : Kernel} {f g t A}
    (path : Link.Chain p out f g) (whole : Whole out.module.items) (ok : p.accepts t A = true) :
    ResultFor out (f (p.entry t)) :=
  AllResults.map (path.finish whole ok) fun _ closed => certify closed.1

#print axioms components
end Yuta.Memory.Complete
