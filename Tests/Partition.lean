import Yuta.Surface.Derivation

namespace Tests.Partition
open Surface

private def cuts : List (List Nat) := [[],[1],[2],[1,1],[0,1,0,1,0,1,0],[20]]

#guard cuts.all fun widths => ((Partition.cut widths [1,2,3]).val.flatten == [1,2,3])
#guard (Partition.cut [0,1,0,2] [1,2,3]).val == [[],[1],[],[2,3],[]]

-- An invalid declaration must fail at every boundary, including empty blocks.
private def inputs : List Made := [
  .const "A" ⟨.index,.univ 0⟩ none,
  .const "x" ⟨.pass .reuse,.global "A"⟩ none,
  .const "y" ⟨.pass .reuse,.global "A"⟩ (some (.global "x"))]

private def accepts (xs : List Made) (widths : List Nat) :=
  (Env.checkBlocks default (Partition.cut widths xs).val).isSome

#guard cuts.all (accepts inputs)
#guard cuts.all fun widths =>
  !(accepts (inputs ++ [.const "z" ⟨.index,.global "unknown"⟩ none]) widths)

#print axioms Surface.World.substitute_context
#print axioms OneContext.Linked.composeMap
#print axioms Surface.Steps.partition_eq
#print axioms Surface.Env.partition_eq
#print axioms OneContext.Built.partition_iff
end Tests.Partition
