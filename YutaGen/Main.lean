import YutaGen.Recover
import YutaGen.Probe

open YutaGen System

def main (args : List String) : IO UInt32 := do
  let mut fuel := 16
  let mut rest := args
  if let "--fuel" :: k :: xs := args then
    let some n := k.toNat? | IO.eprintln "invalid fuel"; return 2
    fuel := n
    rest := xs
  if let "--compare-store" :: xs := rest then
    let base::x::xs := xs | IO.eprintln "expected INTERFACE IMPL..."; return 2
    let sources ← (x::xs).mapM (fun p => IO.FS.readFile (FilePath.mk p))
    match Recover.compareSources (← IO.FS.readFile base) sources fuel with
    | .error e => IO.eprintln e; return 1
    | .ok facts =>
      IO.println s!"shared observations={facts.length} (diagnostic only)"
      for fact in facts do IO.println fact
      return 0
  let guided := rest.head? == some "--guided"
  if guided then rest := rest.drop 1
  let observe := rest.head? == some "--probe-store"
  if observe then rest := rest.drop 1
  if (observe || guided) && rest.length != 2 then IO.eprintln "expected SPEC OUTPUT"; return 2
  let usage := "usage: yuta7 [--fuel N] ([--guided] [--probe-store] SPEC OUTPUT | --infer-store INTERFACE OUTPUT IMPL... | --compare-store INTERFACE IMPL...)"
  let (dst,result) ← match rest with
    | "--infer-store" :: base :: dst :: x :: xs => do
      let sources ← (x::xs).mapM (fun p => IO.FS.readFile (FilePath.mk p))
      pure (dst,Recover.recover (← IO.FS.readFile base) sources fuel)
    | "--infer-store" :: _ => IO.eprintln usage; return 2
    | [src,dst] => do
      let text ← IO.FS.readFile src
      pure (dst,(complete text fuel none guided).map (text,·))
    | _ => IO.eprintln usage; return 2
  match result with
  | .error e => IO.eprintln e; return 1
  | .ok (text,report) =>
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
