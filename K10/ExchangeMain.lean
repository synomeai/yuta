import K10.Exchange

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "usage: k102f PROVIDER.yuta"; return 2
  try
    match Yuta.K10.Exchange.demo (← IO.FS.readFile file) with
    | .ok msg => IO.println msg; return 0
    | .error msg => IO.eprintln msg; return 1
  catch e =>
    IO.eprintln e.toString
    return 1
