import K11.Delivery

open Yuta.K11.Delivery Lean

private def sources (paths : List String) : IO String := do
  if paths.isEmpty then throw (IO.userError "expected source files")
  return String.intercalate "\n" (← paths.mapM fun (p : String) => IO.FS.readFile p)

private def readData {α : Type} [FromJson α] (p : String) : IO α := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile p))
  IO.ofExcept (fromJson? json)

private def usage := IO.userError
  "usage: deliver pack NAME SOURCE... --deps PART... | deliver issue ENTRY LAW:TARGET... --base SOURCE... --parts PART... | deliver check IMAGE ENTRY LAW:TARGET... --base SOURCE... --parts PART..."

def main (args : List String) : IO Unit := do
  if let "pack" :: name :: files := args then
    let src := files.takeWhile (· != "--deps")
    let "--deps" :: inputs := files.drop src.length | throw usage
    let part ← IO.ofExcept (pack name (← sources src) (← inputs.mapM readData))
    IO.println (toJson part).compress
    return
  let (image,entry,args) ← match args with
    | "issue" :: entry :: rest => pure (none,entry,rest)
    | "check" :: image :: entry :: rest => pure (some image,entry,rest)
    | _ => throw usage
  let goals ← (args.takeWhile (· != "--base")).mapM fun text => do
    let [law,target] := text.splitOn ":" | throw usage
    return (law,target)
  let "--base" :: files := args.drop goals.length | throw usage
  let base := files.takeWhile (· != "--parts")
  let "--parts" :: inputs := files.drop base.length | throw usage
  let policy : Policy := ⟨← sources base,entry,goals⟩
  let parts ← inputs.mapM (readData (α := Part))
  match image with
  | none =>
    let manifest ← IO.ofExcept (issue policy parts)
    IO.println (toJson manifest).compress
  | some path =>
    let _ ← IO.ofExcept (receive policy parts (← readData path))
    IO.println s!"verified {entry}, parts={parts.length}, obligations={goals.length}"
