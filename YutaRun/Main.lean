import YutaRun.Store

open YutaRun System

private def requireOK {α} : E α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError e)

private def nat (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "expected natural number")
  return n

private def byte (s : String) : IO UInt8 := do
  let n ← nat s
  if n > 255 then throw (IO.userError "byte out of range")
  return n.toUInt8

private def tag (w k g : String) : IO Ticket := do
  return ⟨← nat w,← nat k,← nat g⟩

private def create (path : FilePath) (text : String) : IO Unit :=
  IO.FS.withFile path .writeNew fun h => do
    h.putStr text
    h.flush

private def encode (s : Store) : String :=
  s!"store-v1 {s.tag.world} {s.tag.key} {s.tag.generation} {s.cells.left} {s.cells.right}\n"

private def readStore (path : FilePath) : IO Store := do
  let text ← IO.FS.readFile path
  let ["store-v1",w,k,g,l,r] := text.trimAscii.toString.splitOn " "
    | throw (IO.userError "invalid store")
  let s : Store := ⟨← tag w k g,← byte l,← byte r⟩
  unless text == encode s do throw (IO.userError "noncanonical store")
  return s

-- A6 uses a fixed, source-only package and a redundant code listing.
-- The program is always compiled locally, never deserialized.
private def snapshot (i p : String) (code : Program) : String :=
  s!"Store/v1 edit\n{reprStr (contract,i,p)}\n{reprStr code}\n"

private def pack (src dst : FilePath) : IO Unit := do
  let i ← IO.FS.readFile (src / "Write.yuta")
  let p ← IO.FS.readFile (src / "Guarantees.yuta")
  unless (← IO.FS.readFile (src / "Buffer.yuta")) == contract do
    throw (IO.userError "contract mismatch")
  let program ← requireOK (build i p)
  IO.FS.createDir dst
  create (dst / "Write.yuta") i
  create (dst / "Guarantees.yuta") p
  create (dst / "entry.txt") (snapshot i p program)

private def receive (dir : FilePath) : IO Program := do
  let files ← dir.readDir
  unless files.size == 3 && files.all (fun x =>
    ["Write.yuta","Guarantees.yuta","entry.txt"].contains x.fileName) do
    throw (IO.userError "unexpected package contents")
  let i ← IO.FS.readFile (dir / "Write.yuta")
  let p ← IO.FS.readFile (dir / "Guarantees.yuta")
  let program ← requireOK (build i p)
  unless (← IO.FS.readFile (dir / "entry.txt")) == snapshot i p program do
    throw (IO.userError "entry mismatch")
  return program

private def step (program : Program) (path : FilePath) (request : Ticket)
    (grant : Bool) (value : UInt8) : IO Receipt := do
  let before ← readStore path
  unless request == before.tag do throw (IO.userError "wrong world, key or generation")
  let ⟨receipt,_⟩ ← requireOK (execute program grant value before.cells)
  if grant then
    let after : Store := ⟨{request with generation := request.generation + 1},receipt.cells⟩
    let staged : FilePath := path.toString ++ ".pending"
    if ← staged.pathExists then throw (IO.userError "pending write exists")
    create staged (encode after)
    let _ ← requireOK (observe before request grant value (← readStore staged))
    IO.FS.rename staged path
  let verified ← requireOK (observe before request grant value (← readStore path))
  IO.println s!"{if grant then "granted" else "denied"} spare={receipt.spare} {encode verified.val |>.trimAscii}"
  return receipt

def main (args : List String) : IO Unit := do
  match args with
  | ["pack",src,dst] => pack src dst
  | ["init",path,w,k,g,l,r] =>
    if ← (FilePath.mk path).pathExists then throw (IO.userError "store already exists")
    create path (encode ⟨← tag w k g,← byte l,← byte r⟩)
  | ["run",dir,path,w,k,g,action,v] =>
    let program ← receive dir
    let t ← tag w k g
    let value ← byte v
    match action with
    | "grant" => discard <| step program path t true value
    | "deny" => discard <| step program path t false value
    | "retry" =>
      let back ← step program path t false value
      discard <| step program path t true back.spare
    | _ => throw (IO.userError "expected grant, deny or retry")
  | _ => throw (IO.userError "pack SRC DST | init FILE WORLD KEY GEN LEFT RIGHT | run DIR FILE WORLD KEY GEN grant|deny|retry VALUE")
