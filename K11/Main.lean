import K11.Composition
import K11.Linker
open Yuta.K11 Yuta.K10.Compare

@[noinline] def bench (s : String) : Except String Nat := do
  let ds ← Yuta.K11.build s
  return ds.codes.length

private def joinFiles (files : List String) : IO String := do
  if files.isEmpty then throw (IO.userError "missing source files")
  return String.intercalate "\n" (← files.mapM fun (f : String) => IO.FS.readFile f)

private def checkLink (args : List String) : IO Unit := do
  let usage := IO.userError "usage: k11 link ENTRY LAW:TARGET... --base FILE... --candidate FILE..."
  let entry :: rest := args | throw usage
  let goals ← (rest.takeWhile (· != "--base")).mapM fun text => do
    let [law,target] := text.splitOn ":" | throw usage
    return (law,target)
  let "--base" :: files := rest.drop goals.length | throw usage
  let base := files.takeWhile (· != "--candidate")
  let "--candidate" :: candidate := files.drop base.length | throw usage
  let link ← IO.ofExcept (Linker.prepare (← joinFiles base) entry goals)
  let _ ← IO.ofExcept (link (← joinFiles candidate))
  IO.println s!"linked {entry}, checked {goals.length} requested obligations"

def main (args : List String) : IO Unit := do
  if let cmd :: rest := args then
    if cmd == "link" then return ← checkLink rest
    let (input,files) ← match cmd,rest with
      | "check",files => pure (none,files)
      | "run",arg::files | "prove-trace",arg::files => do
        let some x := arg.toNat? | throw (IO.userError "expected Nat")
        pure (some x,files)
      | _,_ => throw (IO.userError "usage: k11 [link ENTRY LAW:TARGET... --base FILE... --candidate FILE... | check FILE... | run NAT FILE... | prove-trace DEPTH FILE...]")
    if files.isEmpty then throw (IO.userError "missing source")
    let mut o : Object := ⟨empty,[]⟩
    for file in files do
      let ds ← IO.ofExcept (Yuta.K10.Z.parse.run (← IO.FS.readFile file))
      o ← IO.ofExcept (ds.foldlM add o)
    if let some x := input then
      if cmd == "prove-trace" then
        let _ ← IO.ofExcept (Composition.verify o x)
        IO.println s!"verified depth={x} events={2^(x+1)}"
        return
      let some y := call o x | throw (IO.userError "expected a live unary entry")
      IO.println s!"result={y} nodes={cost o}"
    else IO.println s!"checked={o.api.size} emitted={o.codes.length} nodes={cost o}"
    return
  unless Interaction.test 10 do throw (IO.userError "wrong interaction order")
  IO.println "trace depth=10 events=2048"
  for d in [0,4,8,10,16,32,64,128] do
    let src := repeated d
    let o ← IO.ofExcept (Yuta.K11.build src)
    let mut times := #[]
    for r in [:8] do
      let start ← IO.monoNanosNow
      for i in [:10] do
        unless (← IO.ofExcept (bench (if i%2 == 0 then src else src ++ " "))) == d+1 do
          throw (IO.userError "missing code")
      let elapsed := (← IO.monoNanosNow) - start
      if r > 0 then times := times.push (elapsed / 10)
    if d ≤ 16 then
      unless call o 73 == some 73 do throw (IO.userError "wrong result")
    if d ≤ 10 then
      let mut samples := #[]
      for r in [:8] do
        let start ← IO.monoNanosNow
        let ts ← IO.ofExcept (Yuta.K10.Z.load (if r%2 == 0 then src else src ++ " "))
        let elapsed := (← IO.monoNanosNow) - start
        unless ts.length == d+1 do throw (IO.userError "missing declarations")
        if r > 0 then samples := samples.push elapsed
      IO.println s!"flat depth={d} load_ns={(samples.qsort (· < ·))[3]!}"
    IO.println s!"depth={d} nodes={cost o} build_ns={(times.qsort (· < ·))[3]!}"
