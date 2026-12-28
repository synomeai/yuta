import Yuta.Surface.Compile
import Yuta.Surface.Link
import Yuta.Surface.Exchange
import Yuta.Surface.Choose

open Surface Wasm

/-! Exercise every named live definition in each complete example world.
With group indices on the command line, run just those groups. An error
from Deep is fatal. Count earlier export errors separately. -/
private def programs : List (List String) :=
  let group := fun (dir files : String) => (files.splitOn " ").map (dir ++ "/" ++ ·)
  let word := group "Word" "Word Bytes"
  let own := word ++ group "Outside" "System Tool World"
  let tool := own ++ group "Tool" "Talk Steps"
  (["Choice","Compiler","Count","Deep","Desk","Generic","Guarded","Handler","History","Indexed",
    "Large","Laws","Local","Nest","Pairs","Reach","Switch","Traversal","Words",
    "Data/Bits","Data/List","Data/Nat","Data/Spine","Data/Tree","Shelf","Lex","LinearMerge"].map ([·])) ++
  [group "Box" "Spec Twice Client",group "Machine" "Spec Counter",
   group "Codegen" "Spec Direct Proof",group "Lexer" "Spec Direct Proof",
   group "Sort" "Spec Direct Order",
   group "Notes" "Protocol Spec Impl Proof Run Safety Consequences Privacy Success",
   own ++ ["Copy/Wanted","Outside/Careful","Copy/Copy","Copy/Safe"],
   tool ++ ["Tool/Grep"],tool ++ ["Count/Count","Tool/Decimal","Tool/Wc"]] ++
  (["FirstFit","Last"].map fun x => group "Allocator" s!"Spec {x} Client Laws") ++
  (["Chain","Tagged"].map fun x => group "Queue" s!"Spec {x} Client") ++
  (["High","Low","Recent"].map fun x => group "Policy" s!"Spec {x}") ++
  (["Line","Halves","Rotation Proof"].map fun x => group "Bounded" s!"Spec {x} Client History") ++
  (["Row","Log"].map fun x => word ++ group "Array" s!"Spec {x} Client") ++
  (["Slips","Shelf"].map fun x => group "Loans" s!"Spec Promises {x} Client") ++
  (["Direct","Rebuild"].map fun x => group "Format" s!"Spec {x}") ++
  (["Direct","Routed"].map fun x => group "Frame" s!"Spec {x}") ++
  (["Brackets","Yuta YutaSets Syntax YutaAction"].flatMap fun x =>
    ["Descent","Machine"].map fun y => group "Parser" s!"Grammar Action Sets Lookahead Spec {x} {y} {y}Proof") ++
  [word ++ group "Copy" "Work Limits",group "Format" "Spec Draft",word ++ ["Copy/Work"]]

private def readFiles (ps : List String) : IO (List Surface.Module) := do
  return (← ps.mapM fun p => do
    let path := s!"Examples/{p}.yuta"
    IO.ofExcept (parse path (← IO.FS.readFile path))).flatten

private def exampleWorld (ps : List String) : IO (Option Compile.World) := do
  let all ← readFiles ps
  if ps == ["Queue/Move"] then
    let old ← readFiles ["Queue/Spec","Queue/Chain"]
    let new ← readFiles ["Queue/Spec","Queue/Tagged"]
    let a := release (← IO.ofExcept (certify build old))
    let b := release (← IO.ofExcept (certify build new))
    let v ← IO.ofExcept (sideBySide a.readable b.readable false)
    let spec ← IO.ofExcept v.exchange
    let b ← IO.ofExcept (certify allAtOnce (v.all ++ [spec] ++ all))
    return some (← IO.ofExcept (Compile.world (Surface.release b).world))
  else if ps.contains "Format/Draft" || ps.contains "Array/Spec" then
    let .error msg := certify build all | throw (IO.userError "unfinished example accepted")
    unless msg.startsWith "unfinished" do throw (IO.userError msg)
    return none
  else
    let b ← IO.ofExcept (certify build (← IO.ofExcept (Choose.decided all)))
    IO.println "accepted"
    (← IO.getStdout).flush
    return some (← IO.ofExcept (Compile.world (Surface.release b).world))

def main (args : List String) : IO Unit := do
  let worlds := ["Queue/Move"]::programs
  let files := worlds.flatten.eraseDups
  for path in ← System.FilePath.walkDir "Examples" do
    if path.extension == some "yuta" then
      unless files.any (fun f => path.toString == s!"Examples/{f}.yuta") do
        throw (IO.userError s!"missing example {path}")
  let mut bodies := 0
  let mut exports := 0
  let mut left := 0
  let mut done := 0
  let mut unfinished := 0
  for (ps,index) in worlds.zipIdx do
    unless args.isEmpty || args.contains (toString index) do continue
    IO.println s!"{index} {ps}"
    (← IO.getStdout).flush
    let some w ← exampleWorld ps | do
      unfinished := unfinished+1
      IO.println "unfinished before Compile"
      continue
    done := done+1
    IO.println "compiling exports"
    (← IO.getStdout).flush
    for (name,i) in w.names do
      let some e := w.entries[i]? | throw (IO.userError name)
      unless e.live && e.body.isSome do continue
      match ((Compile.exported [name]).run w).run {} with
      | .error msg =>
        IO.println s!"before Deep {name}: {msg.take 100}"
        left := left+1
      | .ok (_,s) =>
        let fs := Rows.finish s.fns (⟨w.dataStart,s.data⟩ : Tables) s.infos s.layouts
        let _ ← IO.ofExcept (Deep.Check.checked fs)
        exports := exports+1
        bodies := bodies + fs.size
    IO.println s!"cumulative: {exports} exports, {bodies} bodies, {left} left before Deep"
  IO.println s!"{files.length} files listed, {done} complete, {unfinished} unfinished, {exports} exports, {bodies} bodies, {left} left before Deep"
