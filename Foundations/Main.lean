import Foundations.Runtime

def main (args : List String) : IO UInt32 := do
  let [file,a,b,x,y,grant] := args
    | IO.eprintln "usage: f12 FILE FIRST SECOND REPLY REPLY grant|empty"; return 2
  unless grant == "grant" || grant == "empty" do return 2
  try
    match Yuta.F12.Runtime.demo (← IO.FS.readFile file) a b x y (grant == "grant") with
    | .error e => IO.eprintln e; return 1
    | .ok text => IO.println text; return 0
  catch e =>
    IO.eprintln e.toString
    return 1
