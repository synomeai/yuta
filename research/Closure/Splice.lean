import research.Closure.Ports
import research.RootReduction
import Yuta.Kernel.ReducibleElimination

namespace Yuta.Closure
open Yuta.Term Yuta.Metatheory Yuta.Term.Expr Yuta.Foundation

theorem armSplice (b : Expr) (xs : List Expr) :
    splice (openArm b xs.length) xs = apps b xs := by
  have shift : Yuta.Term.subst xs.reverse (lift xs.length b) = b := by
    simpa using dropPrefix xs.reverse [] b
  unfold splice openArm
  rw [← runPlug,runApps,runPlug,shift,indexVars xs _ rfl]

theorem connectStep {x b xs} (p : Connect x b xs) : Step x (splice b xs) := by
  cases p with
  | fn => exact .beta trivial
  | pair => exact .pair trivial
  | family a b c => rw [armSplice]; exact .iota trivial a b c

theorem natural (s : Yuta.Metatheory.Sub) (t : Expr) (xs : List Expr) :
    run s (splice t xs) = splice (run (raises s xs.length) t) (xs.map (run s)) := by
  unfold splice
  rw [runSub,List.length_reverse,List.map_reverse]
end Yuta.Closure
