import YutaLang.Resolve

open YutaLang

def main (args : List String) : IO UInt32 := do
  let mut fuel := 16
  let mut rest := args
  if let "--fuel" :: k :: xs := args then
    let some n := k.toNat? | IO.eprintln "invalid fuel"; return 2
    fuel := n
    rest := xs
  let target::xs := rest | IO.eprintln "expected Spec name"; return 2
  let names := xs.takeWhile (· != "--")
  let paths := xs.drop (names.length + 1)
  if paths.isEmpty then
    IO.eprintln "usage: yuta4 [--fuel N] NAME [Impl.I Proof.P ...] -- FILE ..."
    return 2
  let mut blocks := []
  for path in paths do
    match parse (← IO.FS.readFile path) with
    | .ok bs => blocks := blocks ++ bs
    | .error e => IO.eprintln s!"{path}: {e}"; return 2
  match load fuel blocks target with
  | .error e => IO.eprintln e; return 1
  | .ok pkg =>
    if names.isEmpty then
      IO.println s!"open Spec.{target}: {pkg.spec.tel.names.reverse}"
      return 0
    match assemble fuel pkg names with
    | .error e => IO.eprintln e; return 1
    | .ok _ =>
      IO.println s!"accepted Spec.{target}: {names}"
      return 0
