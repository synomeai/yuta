import Surface.Link
import Surface.Reread

/-! UK-H41. The loop outside the kernel. A checked program is a state, a
question for each state, and the next state for each reply. This loop asks,
does what is asked to real files, and gives the reply back. The kernel and the
machine of `yuta --run` know nothing about files.

Afterwards the choices the outside made are given to the model, and the files
of the model are compared with the real ones. -/
open Surface

private abbrev Run := ExceptT String IO

inductive Tree where
  | node (name : String) (args : List Tree)
  deriving Inhabited

private partial def tree : Syn → Except String Tree
  | .name _ x _ => return .node x []
  | .call _ (.name _ x _) args => return .node x (← args.mapM tree)
  | _ => throw "not a constructor"

private def readTree (s : String) : Except String Tree := do tree (← parseTerm s)

private def byteText (b : UInt8) : String :=
  let bit := fun i => if (b.toNat >>> i) % 2 == 1 then "I" else "O"
  s!"B({", ".intercalate ([7,6,5,4,3,2,1,0].map bit)})"

private def bytesText (b : ByteArray) : String :=
  b.toList.foldr (fun x r => s!"More({byteText x}, {r})") "End"

private partial def bytes (t : Tree) (out : ByteArray := .empty) : Except String ByteArray :=
  match t with
  | .node "End" [] => return out
  | .node "More" [.node "B" bits,r] => do
    let n ← bits.foldlM (init := 0) fun n b => match b with
      | .node "I" [] => pure (2*n+1)
      | .node "O" [] => pure (2*n)
      | _ => throw "not a bit"
    bytes r (out.push (UInt8.ofNat n))
  | _ => throw "not bytes"

/-- What goes wrong, on purpose, and at which question. -/
inductive Fault where
  | none | fail | half | lostDone | lostNot
  deriving BEq

structure Outside where
  source : IO.FS.Handle
  temp : IO.FS.Handle
  tempPath : String
  target : String
  chunk : Nat
  read : ByteArray := .empty

private def attempt (act : IO Unit) : IO Bool := do try act; return true catch _ => return false

/-- Does one question to the real files. Returns the reply and the choice it was. -/
private def answer (o : Outside) (fault : Fault) : Tree → Run (Outside × String × String)
  | .node "Read" [] => do
    if fault != .none then return (o,"Failed","Breaks(End)")
    let some b ← (try some <$> o.source.read o.chunk.toUSize catch _ => pure none : IO (Option ByteArray))
      | return (o,"Failed","Breaks(End)")
    if b.isEmpty then return (o,"Eof","Works")
    return ({o with read := o.read ++ b},s!"Got({bytesText b})",s!"Hands({bytesText b})")
  | .node "Append" [b] => do
    let b ← MonadExcept.ofExcept (bytes b)
    let some' := if fault == .none then b else b.extract 0 (b.size/2)
    let ok ← attempt (do o.temp.write some'; o.temp.flush)
    if ok && fault == .none then return (o,"Done","Works")
    return (o,"Failed",s!"Breaks({bytesText (← IO.FS.readBinFile o.tempPath)})")
  | .node "Commit" [] => do
    let go := attempt (IO.FS.rename o.tempPath o.target)
    match fault with
    | .none => if ← go then return (o,"Done","Works") else return (o,"Failed","Hands(End)")
    | .lostDone => if ← go then return (o,"Silent","Quiet(I)") else return (o,"Silent","Quiet(O)")
    | .lostNot => return (o,"Silent","Quiet(O)")
    | _ => return (o,"Failed","Hands(End)")
  | .node "Discard" [] => do
    discard <| attempt (IO.FS.removeFile o.tempPath)
    return (o,"Done","Works")
  | .node q _ => throw s!"nobody can answer {q}"

private def contents (p : String) : IO ByteArray := do if ← System.FilePath.pathExists p then IO.FS.readBinFile p else return .empty

private def drive (files : List String) (source target : String) (chunk : Nat) (fault : Fault) (at_ : Nat) : Run UInt32 := do
  let all := (← files.mapM fun (p : String) => do MonadExcept.ofExcept (parse p (← IO.FS.readFile p))).flatten
  let b ← MonadExcept.ofExcept (build all)
  unless b.owed.isEmpty do throw "unfinished"
  -- Only a term fills a hole. The outside never does, so nothing is assumed of it here.
  if let h::_ := openHoles all then throw s!"nothing fills {h.2}"
  MonadExcept.ofExcept (Reread.everything all b)
  let call := fun f xs => MonadExcept.ofExcept (m := Run) (Surface.run b.world f xs)
  let old ← contents target
  let tempPath := target ++ ".yuta-part"
  -- Fails when the file is already there: it must be ours alone.
  let temp ← IO.FS.Handle.mk tempPath .writeNew
  let mut o : Outside := {source := ← IO.FS.Handle.mk source .read,temp,tempPath,target,chunk}
  let mut s ← call "Copy.start" []
  let mut choices := []
  let mut steps := 0
  let started ← IO.monoMsNow
  repeat
    match ← MonadExcept.ofExcept (readTree (← call "Copy.ask" [s])) with
    | .node "Next" [q] =>
      let (o',reply,choice) ← answer o (if steps == at_ then fault else .none) q
      o := o'
      choices := choice::choices
      s ← call "Copy.next" [s,reply]
      steps := steps+1
    | .node "Stop" [.node r _] =>
      let took := (← IO.monoMsNow) - started
      let cs := choices.reverse.foldl (fun r c => s!"Then({r}, {c})") "Now"
      let m ← call "Safe.run" [s!"At({← call "Copy.start" []}, Files(End, O, End, {bytesText old}))",cs]
      let .node "At" [_,.node "Files" [read,_,part,goal]] ← MonadExcept.ofExcept (readTree m) | throw "unexpected model"
      let same := (← MonadExcept.ofExcept (bytes read)) == o.read
        && (← MonadExcept.ofExcept (bytes part)) == (← contents tempPath)
        && (← MonadExcept.ofExcept (bytes goal)) == (← contents target)
      IO.println s!"{r}, {steps} steps, {took} ms, model {if same then "agrees" else "DIFFERS"}"
      -- When it is not known whether the commit happened, the part may remain.
      discard <| attempt (IO.FS.removeFile tempPath)
      return if same then 0 else 3
    | _ => throw "unexpected question"
  return 0

def main (args : List String) : IO UInt32 := do
  let (files,rest) := (args.takeWhile (· != "--"),(args.dropWhile (· != "--")).drop 1)
  let go := match rest with
    | [a,b,n] => some (drive files a b (n.toNat?.getD 16) .none 0)
    | [a,b,n,f,k] => some (drive files a b (n.toNat?.getD 16)
        (match f with | "fail" => .fail | "half" => .half | "lost-done" => .lostDone | "lost-not" => .lostNot | _ => .none) (k.toNat?.getD 0))
    | _ => none
  let some go := go | IO.eprintln "usage: copy-host FILE.yuta ... -- SOURCE TARGET CHUNK [fail|half|lost-done|lost-not STEP]"; return 2
  match ← go.run with
  | .ok c => return c
  | .error e => IO.eprintln e; return 1
