import K10.StorageDemo

def main (args : List String) : IO UInt32 := do
  let cmd :: file :: rest := args
    | IO.eprintln "usage: k103 check FILE FIRST SECOND | k103 run FILE FIRST SECOND REPLY REPLY"
      return 2
  try
    match Yuta.K10.Storage.demo (← IO.FS.readFile file) (cmd :: rest) with
    | .ok msg => IO.println msg; return 0
    | .error msg => IO.eprintln msg; return 1
  catch e =>
    IO.eprintln e.toString
    return 1
