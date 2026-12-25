import research.UKModel.Trace

namespace UKModel.Tests

def mutate (src before after : String) : UK2.E String := do
  unless (src.splitOn before).length == 2 do throw s!"fixture drift: {before}"
  return src.replace before after

def suite : UK2.E Unit := do
  -- The auxiliary lemma is still manually encoded.
  unless (include_str "../Examples/P1/Proof.yuta").contains "lemma(initForm,args(c(Capacity)),same(init(c),Ring(Z,pred(c),Z,S(pred(c)),Empty,Empty,Nil))," do
    throw "review the handwritten goals"
  operations
  initForm ring
  let wrongLaw ← mutate fifo "same(events(init(c)),Nil)" "same(events(init(c)),Saved(Nil))"
  reject "false initial event" "type mismatch" (initForm ring wrongLaw)
  reject "unknown observation" "unknown symbol" (initForm ring (wrongLaw.replace "Saved(Nil)" "Unknown(Nil)"))
  let changed ← mutate fifo "same(events(init(c)),Nil)" "same(Nil,events(init(c)))"
  reject "stale proof of reversed equality" "type mismatch" (initForm ring changed)
  treeLaw treeSource
  history fifo
  let bad ← mutate ring "i,S(j),b,S(e),q,w,h" "i,j,b,S(e),q,w,h"
  discard <| project bad
  reject "incorrect capacity" "type mismatch" (initForm bad)
  let swap ← mutate treeSource "Done(Fork(l,r))" "Done(Fork(r,l))"
  discard <| project swap
  reject "swapped children" "type mismatch" (treeLaw swap)
  history (← mutate fifo "dequeue(Ops)" "dequeue(Ops),skip(Ops)")
  reject "duplicated seed" "binder usage" (history (← mutate fifo "dequeue(Ops)" "dequeue(Ops,Ops)"))

#eval show IO Unit from do
  IO.ofExcept suite
  IO.println "UKModel replay and rejection checks passed"

end UKModel.Tests
