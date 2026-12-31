import research.ProgramDriver
import Yuta.Surface.Versions
import Yuta.Surface.Reread
import research.ParameterizedRenaming

/-! The frame layout that the Lean code generator computes, against the parts
of Examples/Frame, for every short field list. -/
namespace Tests.ToolchainFrame
open Yuta.Term Yuta.ProgramEvaluation Yuta.Observation

private def fields : List (String × Field × Bool) :=
  let linear := YutaUsage.Mode.pass .linear
  [("Kept",.stored ⟨linear,.univ 0⟩,false),("Child",.child linear [],true),
   ("Erased",.stored ⟨.index,.univ 0⟩,false),("ErasedChild",.child .index [],true)]

private def lists : Nat → List (List (String × Field × Bool))
  | 0 => [[]]
  | n+1 => let xs := lists n; xs ++ (xs.filter (·.length == n)).flatMap fun l => fields.map (l ++ [·])

private def data (l : List (String × Field × Bool)) : E Expr :=
  l.foldlM (fun t (n,_) => do
    let some (i : Nat) := ["Kept","Child","Erased","ErasedChild"].idxOf? n | throw n
    return .intro "Frame.Fields" 1 [t,.intro "Frame.Field" i []]) (.intro "Frame.Fields" 0 [])

private def slots : List Bool → View
  | [] => .node "Frame.Slots" 0 []
  | b::bs => .node "Frame.Slots" (if b then 1 else 2) [slots bs]

private def spec := include_str "../../Examples/Frame/Spec.yuta"

private def compare (l : List (String × Field × Bool)) (got : View) : E Unit := do
  let want := slots (extend (routeList "k" (l.map (·.2.1)) (l.map (·.2.2))) [])
  unless got == want do throw s!"{l.map (·.1)}"

private def project (name impl : String) : E Yuta.ProjectChecking.Project := do
  let ms := do return (← Surface.parse "Spec" spec) ++ (← Surface.parse name impl)
  match ms.bind Surface.accept with
  | .ok b => Yuta.ProjectChecking.Project.of "Frame" name b.core.env [s!"{name}.frame"]
  | .error e => throw e

/-- By the kernel's own reduction. -/
private def reduced (name impl : String) (n : Nat) : E Nat := do
  let p ← project name impl
  for l in lists n do
    compare l (← observe p.env (.fam "Frame.Slots" []) (.app (.global s!"{name}.frame") (← data l)) 64)
  return (lists n).length

/-- By the code that the generator makes of the part itself. -/
private def compiled (name impl : String) (n : Nat) : E Nat := do
  let p ← project name impl
  let f ← prepare p s!"{name}.frame"
  for l in lists n do compare l (← run f.code 256 (← payload p.env 256 (← data l)))
  return (lists n).length

private def direct := include_str "../../Examples/Frame/Direct.yuta"
private def routed := include_str "../../Examples/Frame/Routed.yuta"

#guard (reduced "Direct" direct 2).toOption == some 21
#guard (reduced "Routed" routed 2).toOption == some 21
#guard (compiled "Routed" routed 5).toOption == some 1365
-- `place` takes two arguments, which this generator does not cover.
#guard !(compiled "Direct" direct 0).isOk

end Tests.ToolchainFrame
