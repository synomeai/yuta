import Yuta.Kernel.Dependencies
import Tests.Witnesses

namespace Tests.Revision
open Yuta.Term Yuta.Metatheory Yuta.Admission ContextExchange Witnesses

-- The last declaration is a client, not a hole. Its derivation was checked
-- before the state type or any operations were known.
private def useCounter : Item := ⟨many,B,some client⟩
private def program := useCounter :: items

private def counter : Option Bool := do
  let ⟨D,log⟩ ← table
  let T := (founds log).2
  let c ← checked T.ready program
  let start := (Module.empty (D := D)).checkpoint
  let edit := start.revise T program c.toPrepared
  let bodies := fun q => [none,some (code q 0),some (code q 1),some (code q 2),some (code q 3)]
  let left ← edit (bodies false)
  let right ← edit (bodies true)
  guard (left.out.scope.sub 4 == B && right.out.scope.sub 4 == .fam "Q" [])
  guard (left.out.items.head?.bind (·.body) == some client)
  -- A new state representation invalidates the old initial value.
  guard (edit [none,none,none,some (code false 2),some (code true 3)]).isNone
  -- A prefix with state and initial value is shared across two later edits.
  let first ← checked T.ready (items.drop 2)
  let cp ← start.revise T (items.drop 2) first.toPrepared [some (code false 2),some B]
  let change := cp.revise T (program.take 3) c.toPrepared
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
  let cp ← linkAll T out (items.drop 3) first.toPrepared [some 0]
  -- With one existing destination slot, level 0 and variable 0
  -- designate the same implementation. Extra fillers are ignored.
  let start ← linkAll T out [] .nil []
  let resumed ← start.resume T (items.drop 3) first.toPrepared [some 0, some 1]
  let revised ← start.revise T (items.drop 3) first.toPrepared [some (.var 0)]
  for m in [cp.out,resumed.out,revised.out] do
    guard (m.items.map (·.body) == [some (.var 0),some B] && m.scope.sub 0 == B)
  let edit := cp.revise T (program.take 4) c.toPrepared
  let l ← edit [none,some (code false 0),some (code false 1),some (code false 2)]
  let .isTrue old := termR T.ready c.known (.var 0) B | none
  -- Link the edited client again over a nonempty module. The original
  -- judgment must still work directly at the final destination.
  let second ← linkAll T out l.out.items l.out.prepared []
  let combined := l.compose T.ready second
  guard (combined.out.items.length == 7)
  guard (@decide _ (combined.ext.recheck T.ready combined.out.known old))
  guard (@decide _ (termR T.ready combined.out.known (run combined.ren.sub (.var 0))
    (run combined.ren.sub B)))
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
  let edit := (Module.empty (D := D)).checkpoint.revise T xs c.toPrepared
  return (edit [some (.var 0)]).isNone && (edit [some (tag "B" 0)]).isSome

#guard linear == some true
-- Two valid replacements can both fail to transport the original
-- judgment when the destination adds a required linear name.
private def extraName (mode : YutaUsage.Mode) (expected : Bool) : Option Bool := do
  let ⟨D,log⟩ ← table
  let T := (founds log).2
  let xs : List Item := [⟨many,B,none⟩]
  let c ← checked T.ready xs
  let .isTrue old := termR T.ready c.known (.var 0) B | none
  let dst ← (Module.empty (D := D)).push T.ready ⟨mode,B,none⟩
  let start ← linkAll T dst [] .nil []
  for n in [0,1] do
    let l ← start.revise T xs c.toPrepared [some (tag "B" n)]
    guard (@decide _ (l.ext.recheck T.ready l.out.known old) == expected)
    guard (@decide _ (termR T.ready l.out.known (.var 0) B) == expected)
  return true

#guard extraName many true == some true
#guard extraName (.pass .linear) false == some true

#print axioms Yuta.Admission.Filling.transport
#print axioms Yuta.Admission.Linked.revise_checked_iff
#print axioms Yuta.Admission.Linked.exchange
end Tests.Revision
