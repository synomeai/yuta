import YutaLang.Open

open YutaLang

def main (args : List String) : IO UInt32 := do
  let mut fuel := 16
  let mut rest := args
  if let "--fuel" :: k :: xs := args then
    let some n := k.toNat? | IO.eprintln "invalid fuel"; return 2
    fuel := n
    rest := xs
  let (input,remaining) := match rest with
    | "--from"::name::xs => (some name,xs)
    | xs => (none,xs)
  let target::xs := remaining | IO.eprintln "expected Spec name"; return 2
  let names := xs.takeWhile (· != "--")
  let providers := names.takeWhile (· != "--with")
  let chosen := names.drop (providers.length + 1)
  if providers.length != names.length && (input.isNone || chosen.isEmpty) then
    IO.eprintln "--with requires --from and a nonempty selection"; return 2
  let paths := xs.drop (names.length + 1)
  if paths.isEmpty then
    IO.eprintln "usage: yuta4 [--fuel N] [--from INPUT] OUTPUT [Impl.I Proof.P ...] [--with Impl.X Proof.Y ...] -- FILE ..."
    return 2
  let mut blocks := []
  for path in paths do
    match parse (← IO.FS.readFile path) with
    | .ok bs => blocks := blocks ++ bs
    | .error e => IO.eprintln s!"{path}: {e}"; return 2
  if let some name := input then
    let labels := blocks.map fun
      | .provider p => p.name
      | .spec label _ => label
    if let .error e := unique "block" labels then IO.eprintln e; return 1
    match prepareOpen fuel blocks name target providers with
    | .error e => IO.eprintln s!"open Spec.{target}: {e}"; return 1
    | .ok checked =>
      if chosen.isEmpty then
        IO.println s!"checked Spec.{name} -> Spec.{target}; requires Spec.{name}: {checked.input.tel.names.reverse}"
        return 0
      let ps := blocks.filterMap fun
        | .provider p => if p.target == name then some p else none
        | _ => none
      match checked.bind fuel ps chosen with
      | .error e => IO.eprintln s!"link Spec.{name}: {e}"; return 1
      | .ok _ =>
        IO.println s!"accepted Spec.{target}: {providers} with Spec.{name}: {chosen}"
        return 0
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
