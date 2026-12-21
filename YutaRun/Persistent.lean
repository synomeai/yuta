import YutaRun.Package
import YutaRun.Packed

open System YutaRun YutaRun.Host YutaRun.V2

private def formatV2 (p : Packed) : String :=
  let prev := p.previous.map toString |>.getD "-"
  s!"store-v2 {p.tag.world} {p.tag.key} {p.tag.generation} {p.word} {prev}\n"

private def readV2 (path : FilePath) : IO Packed := do
  let text ← IO.FS.readFile path
  let ["store-v2",w,k,g,n,old] := text.trimAscii.toString.splitOn " "
    | throw (IO.userError "expected store-v2")
  let t ← tag w k g
  let word ← nat n
  if word >= 65536 then throw (IO.userError "word out of range")
  let prev ← if old == "-" then pure none else do pure (some (← byte old))
  if prev.isSome && t.generation == 0 then throw (IO.userError "invalid previous generation")
  let p : Packed := ⟨t,word,prev⟩
  unless text == formatV2 p do throw (IO.userError "noncanonical store-v2")
  return p

private def checkTag (actual requested : Ticket) : IO Unit := do
  unless actual == requested do throw (IO.userError "wrong world, key or generation")

private def pending (path : FilePath) : FilePath := path.toString ++ ".a8-pending"

-- A single writer owns the path and both staging names. Only the main
-- path is authoritative. A staged file is never replayed after restart.
private def publish (path : FilePath) (p : Packed) (stageOnly := false) : IO Unit := do
  let tmp := pending path
  if ← tmp.pathExists then throw (IO.userError "pending write exists; recover first")
  create tmp (formatV2 p)
  unless (← readV2 tmp) == p do throw (IO.userError "staging mismatch")
  if stageOnly then return
  IO.FS.rename tmp path
  unless (← readV2 path) == p do throw (IO.userError "publication mismatch")

private def ensureNoLegacyWrite (path : FilePath) : IO Unit := do
  if ← (FilePath.mk (path.toString ++ ".pending")).pathExists then
    throw (IO.userError "legacy pending write")

private def migrate (dir path : FilePath) (request : Ticket) : IO Unit := do
  let _ ← receive dir
  ensureNoLegacyWrite path
  let old ← readStore path
  checkTag old.tag request
  let next := V2.encode old
  unless view next == old do throw (IO.userError "migration mismatch")
  publish path next
  IO.println s!"migrated {(Host.encode (view next)).trimAscii}"

private def runEdit (dir path : FilePath) (request : Ticket)
    (action : String) (v : UInt8) : IO Unit := do
  unless ["grant","deny","stage"].contains action do throw (IO.userError "invalid action")
  let program ← receive dir
  let p ← readV2 path
  checkTag p.tag request
  if ← (pending path).pathExists then throw (IO.userError "pending write exists; recover first")
  let grant := action != "deny"
  let before := view p
  let ⟨receipt,_⟩ ← requireOK (execute program grant v before.cells)
  let next := advance p grant v
  unless (view next).cells == receipt.cells do throw (IO.userError "receipt mismatch")
  if grant then
    publish path next (action == "stage")
    if action == "stage" then
      IO.println "staged; not committed"
      return
  let checked ← requireOK (observe before request grant v (view (← readV2 path)))
  IO.println s!"{if grant then "granted" else "denied"} spare={receipt.spare} {(Host.encode checked.val).trimAscii}"

-- Explicit abort is safe only with the writer stopped. Never interpret
-- incomplete bytes or delete a file at an arbitrary caller-supplied path.
private def abortPending (path : FilePath) : IO Unit := do
  let tmp := pending path
  if ← tmp.pathExists then IO.FS.removeFile tmp

private def recover (path : FilePath) (request : Ticket) (v : UInt8) : IO Unit := do
  let p ← readV2 path
  match status p request v with
  | .uncommitted =>
    abortPending path
    IO.println s!"uncommitted retry={v}"
  | .committed old =>
    IO.println s!"committed previous={old} generation={p.tag.generation}"
  | .unknown => throw (IO.userError "unknown outcome; do not retry")

def main (args : List String) : IO Unit := do
  match args with
  | ["migrate",dir,path,w,k,g] => migrate dir path (← tag w k g)
  | ["abort-migration",path,w,k,g] =>
    ensureNoLegacyWrite path
    checkTag (← readStore path).tag (← tag w k g)
    abortPending path
    IO.println "v1 unchanged"
  | ["read",path,w,k,g] =>
    let p ← readV2 path
    checkTag p.tag (← tag w k g)
    IO.print (Host.encode (view p))
  | ["run",dir,path,w,k,g,action,v] =>
    runEdit dir path (← tag w k g) action (← byte v)
  | ["recover",path,w,k,g,v] => recover path (← tag w k g) (← byte v)
  | _ => throw (IO.userError "migrate DIR FILE W K G | abort-migration FILE W K G | read FILE W K G | run DIR FILE W K G grant|deny|stage V | recover FILE W K G V")
