import Surface.Link
open Surface

private def usage := "usage: yuta1 FILE.yuta ... [--run FUNCTION INPUT ...]"

def main (args : List String) : IO UInt32 := do
  let files := args.takeWhile (· != "--run")
  let rest := (args.drop files.length).drop 1
  if files.isEmpty then IO.eprintln usage; return 2
  let mut all : List Module := []
  for path in files do
    match parse path (← IO.FS.readFile path) with
    | .ok ms => all := all ++ ms
    | .error e => IO.eprintln e; return 1
  let missing := openHoles all
  let result : Err String := do
    let w ← build all
    match rest with
    | [] =>
      if missing.isEmpty then return "checked" else return s!"checked, open: {", ".intercalate (missing.map Prod.snd)}"
    | f::inputs =>
      let some key := (all.map (·.name ++ "." ++ f)).find? fun k => w.fns.any (·.1 == k)
        | throw s!"unknown function {f}"
      run w key inputs
  match result with
  | .ok s => IO.println s; return 0
  | .error e => IO.eprintln e; return 1
