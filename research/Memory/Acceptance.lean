import Yuta.Surface.Direct
import research.Memory.Main

namespace Surface.Kernel
open Yuta.Term Yuta.Admission Yuta.Memory

/-- Check the entry as written by the surface kernel, then expand its definitions. -/
theorem memory {d : Kernel} {t ty : Expr} (accepted : d.accepts t ty = true)
    (whole : Whole d.module.items) :
    AllResults d.fams.sig ((scope d.module.items).at_ (d.entry t))
      (Guarantees d.fams.sig ((scope d.module.items).at_ (d.entry t))) := by
  obtain ⟨_,ok⟩ := d.acceptedTerm accepted
  rw [d.module.eq] at ok
  exact guarantees d.log.tabled d.module.built whole ok

end Surface.Kernel
