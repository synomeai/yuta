import YutaGen.Backward
import YutaGen.Prove
import YutaGen.Discover
import YutaGen.Realize

def main (args : List String) : IO UInt32 := do
  if let "need-spec"::rest := args then return ← YutaGen.Backward.cli "need-spec" rest
  if let "need"::rest := args then return ← YutaGen.Backward.cli "need" rest
  if let "backward"::rest := args then return ← YutaGen.Backward.cli "backward" rest
  if let "refine"::rest := args then return ← YutaGen.Prove.refineCli rest
  if let "prove"::rest := args then return ← YutaGen.Prove.cli rest
  if let "search"::rest := args then return ← YutaGen.Discover.cli rest
  let args := if args.length == 2 then args ++ ["direct"] else args
  let [src,dir,mode] := args | IO.eprintln "usage: yuta-gen SPEC NEW_DIR [direct|rebuild]"; return 2
  unless ["direct","rebuild"].contains mode do IO.eprintln "expected direct or rebuild"; return 2
  try
    let dst := System.FilePath.mk dir
    if ← dst.pathExists then IO.eprintln "output directory already exists"; return 1
    let result := YutaGen.Realize.generate (← IO.FS.readFile src) (mode == "direct")
    match result with
    | .error e => IO.eprintln e; return 1
    | .ok (impl,proof) =>
      IO.FS.createDir dst
      IO.FS.writeFile (dst / "Impl.yuta") impl
      IO.FS.writeFile (dst / "Proof.yuta") proof
      IO.println s!"generated and rechecked {dst}"
      return 0
  catch e =>
    IO.eprintln e
    return 1
