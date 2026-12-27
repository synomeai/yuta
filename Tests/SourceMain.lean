import Tests.PartReading

/-- The examples first, then `N` random programs. -/
def main (args : List String) : IO Unit := do
  if let "nested"::n::more := args then
    return ← Tests.SourceSearch.nestedSearch (n.toNat?.getD 400) (more == ["broken"])
  if let "lex"::n::more := args then
    return ← Tests.SourceSearch.lexSearch (n.toNat?.getD 400) (more == ["broken"])
  if let "holes"::args := args then
    return ← Tests.SourceSearch.main args (holes := true)
  if let "seed"::n::more := args then
    let (src,r) := Tests.SourceSearch.trial (n.toNat?.getD 0) !more.isEmpty
    IO.println src
    IO.println (match r with
      | .error m | .ok (.error m) => m
      | .ok (.ok s) => s!"{s.same} calls agree, wrong: {s.wrong}")
    for (law,good) in Tests.SourceSearch.equations src ((Surface.parse "" src).toOption.getD []) do
      IO.println s!"equation {good}: {Tests.SourceSearch.holds law == good}"
    return
  if let "parts"::args := args then
    return ← Tests.PartReading.main args
  Tests.SourceMeaning.main []
  Tests.SourceSearch.main args
  Tests.SourceSearch.lexSearch ((args.head?.bind (·.toNat?)).getD 400) false
