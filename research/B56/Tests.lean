import research.B56.Sharing

namespace B56
def words : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [] :: (words n).flatMap fun xs => [0::xs,1::xs,2::xs]

def tests : B53.E Nat := do
  let mut count := 0
  let c ← B54.compile ds worker
  let both ← B54.compile ds (twice B53.many 0)
  for xs in words 4 do
    let t := B53.Term.app worker (input xs)
    B54.Differential.compare ds t (input (xs.map Nat.succ))
    let v := encode xs
    let some plan := execute c v 512 | throw "entry"
    unless plan == xs.map Nat.succ do throw "successor"
    let .pair p q ← YutaRun.eval 512 [v,encode xs.reverse]
      (.app (.app both (.slot 0)) (.slot 1)) | throw "sharing"
    unless readL 512 p == some plan && readL 512 q == some plan.reverse do throw "order"
    for rs in B54.World.replies 5 do
      let target := expected xs rs 9 11
      for i in [:rs.length+1] do
        let a := rs.take i
        let b := rs.drop i
        let some u := guarded 7 ⟨9,11,plan,[]⟩ a | throw "handoff"
        let some z := guarded 7 u b | throw "resume"
        unless z == target && view (stream (stream ⟨9,11,xs,[]⟩ a) b) == z do throw "trace"
        if z.epoch > 11 && (submit 7 z ⟨7,11⟩ true).isSome then throw "stale"
        if (submit 7 z ⟨8,z.epoch⟩ true).isSome then throw "foreign"
        count := count+1
  unless count == 38841 do throw "coverage"
  -- The wrong operation uses each argument exactly once and still typechecks.
  let wrong ← B54.compile ds (program (cons (.var 2) (.var 0)))
  unless execute wrong (encode [0]) 128 == some [0] do throw "mutation"
  if run wrong (encode [0]) 128 0 0 0 [true] [] == some (expected [0] [true] 0 0) then
    throw "missed semantic mutation"
  -- Having no replies doesn't bypass the strict VM's traversal.
  unless (run c (encode []) 32 1 0 0 [] []).isSome &&
    (run c (encode (List.replicate 64 0)) 32 1 0 0 [] []).isNone &&
    (run c (encode (List.replicate 64 0)) 2048 1 0 0 [] []).isSome do throw "fuel"
  return count

#eval tests
#guard tests.isOk
end B56
