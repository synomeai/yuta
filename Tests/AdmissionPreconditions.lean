import Yuta.Kernel_AdmissionPreconditions

namespace Yuta.Foundation.AdmissionWP
open Yuta.Term Yuta.Metatheory Yuta.Admission

namespace Tests
private abbrev families : Fams := {sig := {}}
private theorem table : Table families := Log.nil.tabled.table.2
private def accepted (t : Expr) := (scan table.ready Known.empty t).isSome
#guard accepted (.univ 0)
#guard accepted (.app (.lam .once (.linear) (.univ 1) (.var 0)) (.univ 0))
#guard !accepted (hide (.univ 1) (.univ 0))
#guard !accepted (.var 0)
end Tests

end Yuta.Foundation.AdmissionWP
