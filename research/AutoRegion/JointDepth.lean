import Yuta.Ownership.JointDepth

namespace AutoRegion.Joint.Depth
open Yuta.Term Surface.Machine
section Examples
private def bit := Expr.fam "B" []
private def one := Expr.intro "B" 1 []
private def repeated : Nat → Expr
  | 0 => one
  | n+1 => .app (.lam .once lin bit (.var 0)) (repeated n)

private def limits : Option (List Bool) := do
  let k ← (default : Surface.Kernel).push
    (.data "B" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
  let q ← (check k (k.entry (repeated 12))).toOption
  return [0,1,11,12,13,14,15,32].map fun i => (reference q i).toOption.isSome

#guard limits == some [false,false,false,false,true,true,true,true]
end Examples
end AutoRegion.Joint.Depth
