import K10.RetryDemo

def main (args : List String) : IO UInt32 := do
  let cmd :: file :: rest := args
    | IO.eprintln "usage: k102 check FILE MODE | k102 run FILE MODE FIRST SECOND"; return 2
  try
    match Yuta.K10.Retry.demo (← IO.FS.readFile file) (cmd :: rest) with
    | .ok output => IO.println output; return 0
    | .error e => IO.eprintln e; return 1
  catch e =>
    IO.eprintln e.toString
    return 1
