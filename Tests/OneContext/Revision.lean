import Yuta.Kernel.OneContext.Revision
import Tests.Witnesses

namespace Tests.Revision
open UK2 UK3 OneContext ContextExchange Witnesses

-- The last declaration is a client, not a hole. Its derivation was checked
-- before the state type or any operations were known.
private def useCounter : Item := ⟨many,B,some client⟩
private def program := useCounter :: items

private def counter : Option Bool := do
  let ⟨D,log⟩ ← table
  let T := (founds log).2
  let c ← checked T.ready program
  let start := (Module.empty (D := D)).checkpoint
  let edit := start.revise T program c.built
  let bodies := fun q => [none,some (code q 0),some (code q 1),some (code q 2),some (code q 3)]
  let left ← edit (bodies false)
  let right ← edit (bodies true)
  guard (left.out.scope.sub 4 == B && right.out.scope.sub 4 == .fam "Q" [])
  guard (left.out.items.head?.bind (·.body) == some client)
  -- A new state representation invalidates the old initial value.
  guard (edit [none,none,none,some (code false 2),some (code true 3)]).isNone
  -- A prefix with state and initial value is shared across two later edits.
  let first ← checked T.ready (items.drop 2)
  let cp ← start.revise T (items.drop 2) first.built [some (code false 2),some B]
  let change := cp.revise T (program.take 3) c.built
  let a ← change [none,some (code false 0),some (code false 1)]
  let b ← change [none,some (code false 0),some (code false 0)]
  guard (change [none,some (code false 0),some B]).isNone
  return a.out.scope.sub 2 == code false 1 && b.out.scope.sub 2 == code false 0

#guard counter == some true

-- An ordinary modular link first supplies S from another module. The edit
-- then fills the three remaining holes under the resulting renaming.
private def mixed : Option Bool := do
  let ⟨D,log⟩ ← table
  let T := (founds log).2
  let c ← checked T.ready program
  let first ← checked T.ready (items.drop 3)
  let out ← (Module.empty (D := D)).push T.ready ⟨.copied,.univ 0,some B⟩
  let cp ← linkAll T out (items.drop 3) first.built [some 0]
  let edit := cp.revise T (program.take 4) c.built
  let l ← edit [none,some (code false 0),some (code false 1),some (code false 2)]
  let .isTrue old := termR T.ready c.known (.var 0) B | none
  return l.out.items.length == 6 && @decide _ (l.ext.recheck T.ready l.out.known old) &&
    (edit [none,none,none,some (code true 2)]).isNone

#guard mixed == some true

-- Same type in both cases. A reusable implementation may not capture
-- the linear input, even though it may use a closed constructor.
private def linear : Option Bool := do
  let ⟨D,log⟩ ← table
  let T := (founds log).2
  let xs : List Item := [⟨many,B,none⟩,⟨.pass .linear,B,none⟩]
  let c ← checked T.ready xs
  let edit := (Module.empty (D := D)).checkpoint.revise T xs c.built
  return (edit [some (.var 0)]).isNone && (edit [some (tag "B" 0)]).isSome

#guard linear == some true
end Tests.Revision
