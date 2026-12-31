import research.tests.ParameterSearch

def main (args : List String) : IO UInt32 := do
  let [mu,seed,rounds] := args | return 2
  if let some slip := [("columns",ParameterSearch.Slip.none),("columns-capture",.capture)].lookup mu then
    let s ← ParameterSearch.columns slip seed.toNat! rounds.toNat!
    return if slip == .none && s.bad > 0 then 1 else 0
  let some m := [("none",Yuta.Typing.Mutation.none),("uniform",.uniform),("small",.small),("share",.share),("stored",.stored)].lookup mu | return 2
  let s ← ParameterSearch.campaign m seed.toNat! rounds.toNat! 5
  return if mu == "none" && s.bad > 0 then 1 else 0
