import YutaRun.Store

namespace YutaRun.Host
open System

def requireOK {α} : E α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError e)

def nat (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "expected natural number")
  return n

def byte (s : String) : IO UInt8 := do
  let n ← nat s
  if n > 255 then throw (IO.userError "byte out of range")
  return n.toUInt8

def tag (w k g : String) : IO Ticket := do
  return ⟨← nat w,← nat k,← nat g⟩

def create (path : FilePath) (text : String) : IO Unit :=
  IO.FS.withFile path .writeNew fun h => do
    h.putStr text
    h.flush

def encode (s : Store) : String :=
  s!"store-v1 {s.tag.world} {s.tag.key} {s.tag.generation} {s.cells.left} {s.cells.right}\n"

def readStore (path : FilePath) : IO Store := do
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

def pack (src dst : FilePath) : IO Unit := do
  let i ← IO.FS.readFile (src / "Write.yuta")
  let p ← IO.FS.readFile (src / "Guarantees.yuta")
  unless (← IO.FS.readFile (src / "Buffer.yuta")) == contract do
    throw (IO.userError "contract mismatch")
  let program ← requireOK (build i p)
  IO.FS.createDir dst
  create (dst / "Write.yuta") i
  create (dst / "Guarantees.yuta") p
  create (dst / "entry.txt") (snapshot i p program)

def receive (dir : FilePath) : IO Program := do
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

end YutaRun.Host
