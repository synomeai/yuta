import research.PrinciplesClosurePorts
import research.PrinciplesRulesKernel
import Yuta.Kernel.UK3.Elimination

namespace Yuta.Closure
open UK2 UK3 UK2.Expr Yuta.Foundation

theorem armSplice (b : Expr) (xs : List Expr) :
    splice (openArm b xs.length) xs = apps b xs := by
  have shift : UK2.subst xs.reverse (lift xs.length b) = b := by
    simpa using dropPrefix xs.reverse [] b
  unfold splice openArm
  rw [← runPlug,runApps,runPlug,shift,indexVars xs _ rfl]

theorem connectStep {x b xs} (p : Connect x b xs) : Step x (splice b xs) := by
  cases p with
  | fn => exact .beta trivial
  | pair => exact .pair trivial
  | family a b c => rw [armSplice]; exact .iota trivial a b c

theorem natural (s : UK3.Sub) (t : Expr) (xs : List Expr) :
    run s (splice t xs) = splice (run (raises s xs.length) t) (xs.map (run s)) := by
  unfold splice
  rw [runSub,List.length_reverse,List.map_reverse]
end Yuta.Closure
