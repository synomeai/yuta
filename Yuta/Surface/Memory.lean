import Yuta.Surface.Kernel
import Yuta.Kernel.Memory.Main

namespace Surface.Kernel
open UK2 OneContext Yuta.Memory

/-- Check the entry as written by the surface kernel, then expand its definitions. -/
theorem memory {d : Kernel} {t ty : Expr} (accepted : d.accepts t ty = true)
    (whole : Whole d.module.items) :
    AllResults d.fams.sig ((scope d.module.items).at_ (d.entry t))
      (Guarantees d.fams.sig ((scope d.module.items).at_ (d.entry t))) := by
  unfold accepts at accepted
  have h := (Bool.and_eq_true _ _ |>.mp accepted).2
  split at h
  · rename_i checked _
    obtain ⟨_,ok⟩ := checked.2.2
    rw [d.module.eq] at ok
    exact guarantees d.log.tabled d.module.built whole ok
  · contradiction

end Surface.Kernel
