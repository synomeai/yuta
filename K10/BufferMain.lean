import K10.BufferDemo

def main (args : List String) : IO UInt32 := do
  let cmd :: file :: rest := args
    | IO.eprintln "usage: k105 check FILE READER | k105 run FILE READER -- VALUES"
      return 2
  try
    match Yuta.K10.Buffer.demo (← IO.FS.readFile file) (cmd :: rest) with
    | .ok msg => IO.println msg; return 0
    | .error msg => IO.eprintln msg; return 1
  catch e =>
    IO.eprintln e.toString
    return 1
