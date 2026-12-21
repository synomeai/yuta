import K10
open Yuta.K10

private def usage := "usage: yuta check FILE.yuta | yuta run FILE.yuta ARG ..."

def main (args : List String) : IO UInt32 := do
  let cmd :: file :: inputs := args | IO.eprintln usage; return 2
  unless cmd == "run" || (cmd == "check" && inputs.isEmpty) do
    IO.eprintln usage
    return 2
  try
    let src ← IO.FS.readFile file
    let result :=
      if cmd == "check" then verify src |>.map (fun p => s!"checked {p.label}")
      else evaluate src inputs
    match result with
    | .ok output => IO.println output; return 0
    | .error msg => IO.eprintln s!"{file}: {msg}"; return 1
  catch err =>
    IO.eprintln s!"{file}: {err}"
    return 1
