import K10.Pilot
open Yuta.K10.Pilot

def main (args : List String) : IO UInt32 := do
  try
    let result ← match args with
      | ["impl",f] => implement <$> IO.FS.readFile f
      | ["proof",f] => prove <$> IO.FS.readFile f
      | ["infer",f] => inferSpec <$> IO.FS.readFile f
      | ["move",f] => move <$> IO.FS.readFile f
      | ["require",f,c] => do
        let goal ← IO.FS.readFile f
        pure (requireSpec goal (← IO.FS.readFile c))
      | _ =>
        IO.eprintln "usage: k101 (impl|proof|infer|move) FILE | k101 require GOAL CLIENT"
        return 2
    match result with
    | .ok text => IO.println text; return 0
    | .error e => IO.eprintln e; return 1
  catch e =>
    IO.eprintln e.toString
    return 1
