import YutaGen.Probe

open YutaGen System

def main (args : List String) : IO UInt32 := do
  let mut fuel := 16
  let mut rest := args
  if let "--fuel" :: k :: xs := args then
    let some n := k.toNat? | IO.eprintln "invalid fuel"; return 2
    fuel := n
    rest := xs
  let observe := rest.head? == some "--probe-store"
  if observe then rest := rest.drop 1
  let [src,dst] := rest | IO.eprintln "usage: yuta7 [--fuel N] [--probe-store] SPEC OUTPUT"; return 2
  let text ← IO.FS.readFile src
  match generate text fuel with
  | .error e => IO.eprintln e; return 1
  | .ok report =>
    for stat in report.stats do IO.println stat
    if report.results.isEmpty then
      IO.eprintln "no solution within search rules"
      return 3
    if observe then
      match compareStore report.defs report.results with
      | .error e => IO.eprintln e; return 1
      | .ok lines => for line in lines do IO.println line
    let root := FilePath.mk dst
    IO.FS.createDir root
    for solution in report.results, i in [1:report.results.length+1] do
      let dir := root / toString i
      IO.FS.createDir dir
      for (name,source) in ("Buffer.yuta",text)::solution.files do
        IO.FS.withFile (dir / name) .writeNew fun h => do
          h.putStr source
          h.flush
    IO.println s!"verified={report.results.length}"
    return 0
