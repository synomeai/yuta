import Tests.SourceSearch

open Surface Tests

def compareBoth (label : String) (ms : List Module) (b : Built) : IO (Nat × Nat) := do
  let old := Reread.everything ms b (hints := false)
  let new := Reread.everything ms b (hints := true)
  if old.isOk != new.isOk then IO.println s!"difference {label} old={repr old} new={repr new}"
  return (if old.isOk then 1 else 0, if new.isOk then 1 else 0)

def main (args : List String) : IO Unit := do
  let count := ((args.headD "400").toNat?).getD 400
  for holes in [false,true] do
    let mut tally := (0,0)
    let mut made := 0
    let mut changed := 0
    for seed in [:count] do
      if seed % 50 == 0 then
        IO.println s!"parts={holes} at {seed}"
        (← IO.getStdout).flush
      let src := ((if holes then SourceSearch.parts else SourceSearch.program).run (mkStdGen seed)).1
      let .ok ms := parse "" src | continue
      let .ok b := Surface.build ms | continue
      let (x,y) ← compareBoth s!"parts={holes} seed={seed}" ms b
      if x != y then changed := changed+1
      tally := (tally.1+x,tally.2+y)
      made := made+1
    IO.println s!"parts={holes} generated={count} built={made} old,new={tally} changes={changed}"
    if changed != 0 then throw (IO.userError "unexpected acceptance change")
