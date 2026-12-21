import K10.Self
open Yuta.K10.Self

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "usage: k106 FILE ...")
  let mut ds : Defs := []
  for file in args do
    match load (← IO.FS.readFile file) ds with
    | .error e => throw (IO.userError s!"{file}: {e}")
    | .ok next =>
      IO.println s!"{file}: K7 accepted {next.length - ds.length} declarations"
      ds := next
