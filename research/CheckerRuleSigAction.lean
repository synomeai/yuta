import Yuta.Kernel.UK3.SigAction
import Yuta.Kernel.UK3.SigMap
import Yuta.Kernel.UK3.Parallel
import research.CheckerRuleJudgment
import Yuta.Kernel.UK2.Expansion

/-! The action of a signature morphism on raw terms commutes with
substitution, reduction, conversion and the branch layout. -/
namespace UK3
open UK2
namespace SigMap

variable {θ η : SigMap}

/-! Declarations -/

end SigMap

namespace SigMap
variable {θ : SigMap}

/-! The identity. -/

end SigMap

theorem SigMap.actTable (ds : Delta.Table) (t : Expr) : (SigMap.table ds).act t = expand ds t := by
  induction t using Expr.rec
    (motive_2 := fun xs => xs.map (SigMap.table ds).act = xs.map (expand ds)) <;>
    simp_all [SigMap.act,expand,SigMap.table]

theorem SigMap.table_eq (ds : Delta.Table) : (SigMap.table ds).act = expand ds :=
  funext (SigMap.actTable ds)

end UK3
