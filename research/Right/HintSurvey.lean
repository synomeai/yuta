import Tests.SourceSearch

open Surface Tests

def main (args : List String) : IO Unit := do
  let count := ((args.headD "400").toNat?).getD 400
  for holes in [false,true] do
    let mut made := 0
    for seed in [:count] do
      if seed % 50 == 0 then
        IO.println s!"parts={holes} at {seed}"
        (← IO.getStdout).flush
      let src := ((if holes then SourceSearch.parts else SourceSearch.program).run (mkStdGen seed)).1
      let .ok ms := parse "" src | continue
      let .ok b := Surface.build ms | continue
      unless (Reread.everything ms b).isOk do throw (IO.userError s!"rejected parts={holes} seed={seed}")
      made := made+1
    IO.println s!"parts={holes} generated={count} built and accepted={made}"
    unless made == count do throw (IO.userError "generator or build failure")
