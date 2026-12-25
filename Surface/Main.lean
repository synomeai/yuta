import Surface.Reread
open Surface

private def usage := "usage: yuta FILE.yuta ... [--run FUNCTION (INPUT ... | -)]"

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
  let result : Err Built := build all
  let b ← match result with
    | .ok r => pure r
    | .error e => IO.eprintln e; return 1
  let (w,owed) := (b.world,b.owed)
  unless owed.isEmpty do
    IO.println ("unfinished\n" ++ "\n".intercalate (owed.map Hole.show))
    return 1
  if let .error e := Reread.everything all b then IO.eprintln e; return 1
  match rest with
  | [] =>
    IO.println (if missing.isEmpty then "checked" else s!"checked, open: {", ".intercalate (missing.map Prod.snd)}")
    return 0
  | f::inputs =>
    let some key := (all.map (·.name ++ "." ++ f)).find? fun k => w.fns.any (·.1 == k)
      | IO.eprintln s!"unknown function {f}"; return 1
    -- `-` reads one call from each line, with a tab between its inputs.
    let mut calls := [inputs]
    if inputs == ["-"] then
      let text ← (← IO.getStdin).readToEnd
      calls := (text.splitOn "\n").filter (· != "") |>.map (·.splitOn "\t")
    for c in calls do
      match run w key c with
      | .ok s => IO.println s
      | .error e => IO.eprintln e; return 1
    return 0
