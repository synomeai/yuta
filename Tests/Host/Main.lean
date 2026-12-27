import Tests.Host.Outside

/-! UK-H41, UK-H48. The loop outside the kernel, for every tool: what fills the
Spec `Tool` (`Examples/Outside/Tool.yuta`). It asks, does what is asked to real
files, and gives the reply back.

    host [OPTION ...] TOOL.yuta ... -- [ARGUMENT] < input > output

    --from FILE  --to FILE   the input and the output. A file is replaced when the
                             tool says `Commit`, and nobody sees a part of it
    --chunk N                how much is read at once
    --proved                 the machine of `yuta --run`, which is slower
    --model                  do the same to the files of `World.act`, compare
    --fault KIND STEP        fail, half, lost-done or lost-not at this step

It ends with the number of the tool, with 3 when it cannot go on, and with 4 when
the model has another answer or other files. -/
open Surface Outside

private abbrev Run := ExceptT String IO
private def ok (x : Except String α) : Run α := MonadExcept.ofExcept x

/-- What goes wrong, on purpose. -/
inductive Fault where
  | none | fail | half | lostDone | lostNot
  deriving BEq

structure Options where
  source : Option String := none
  target : Option String := none
  chunk : Nat := 65536
  proved : Bool := false
  model : Bool := false
  fault : Fault := .none
  step : Nat := 0

private def contents (p : String) : IO ByteArray := do if ← System.FilePath.pathExists p then IO.FS.readBinFile p else return .empty
private def attempt (act : IO Unit) : IO Bool := do try act; return true catch _ => return false

/-- Where the output goes. -/
inductive Output where
  /-- What is written is seen at once, and stays. -/
  | stream (h : IO.FS.Stream)
  /-- A file of our own, while there is one, and the file that others see. -/
  | file (temp target : String) (mine : Option IO.FS.Handle)

/-- Our own file. It is an error when somebody has one with this name. -/
private def Output.ready : Output → IO Output
  | .file temp target none => do return .file temp target (some (← IO.FS.Handle.mk temp .writeNew))
  | o => return o

private def Output.clear : Output → IO Output
  | .file temp target (some _) => do discard <| attempt (IO.FS.removeFile temp); return .file temp target none
  | o => return o

private def con (name : String) (xs : List Data := []) : Data := .con name xs

/-- Does one request. Returns the reply, and which choice of `World` it was. -/
private def answer (input : IO.FS.Stream) (o : Output) (chunk : Nat) (fault : Fault) : Data → Run (Output × Data × Data)
  | .con "Read" [] => do
    let b ← if fault != .none then pure none else (try some <$> input.read chunk.toUSize catch _ => pure none : IO (Option ByteArray))
    return match b with
      | none => (o,con "Failed",con "Breaks" [.bytes .empty])
      | some b => if b.isEmpty then (o,con "Eof",con "Works") else (o,con "Got" [.bytes b],con "Hands" [.bytes b])
  | .con "Write" [.bytes b] => do
    let some o ← (try some <$> o.ready catch _ => pure none : IO (Option Output)) | return (o,con "Failed",con "Breaks" [.bytes .empty])
    let part := if fault == .none then b else b.extract 0 (b.size/2)
    let fine ← attempt (match o with
      | .stream h => do h.write part; h.flush
      | .file _ _ (some h) => do h.write part; h.flush
      | .file .. => throw (.userError "no file"))
    if fine && fault == .none then return (o,con "Done",con "Works")
    let left ← match o with | .file temp .. => contents temp | _ => pure .empty
    return (o,con "Failed",con "Breaks" [.bytes left])
  | .con "Commit" [] => do
    let done := con "Quiet" [con "1"]
    let not_ := con "Quiet" [con "0"]
    if fault == .lostNot then return (o,con "Silent",not_)
    let .file temp target _ := o | return (o,con "Done",con "Works")
    let some o ← (try some <$> o.ready catch _ => pure none : IO (Option Output)) | return (o,con "Failed",con "Hands" [.bytes .empty])
    let fine ← if fault == .fail || fault == .half then pure false else attempt (IO.FS.rename temp target)
    unless fine do return (o,con "Failed",con "Hands" [.bytes .empty])
    let o := .file temp target none
    return if fault == .lostDone then (o,con "Silent",done) else (o,con "Done",con "Works")
  | .con "Discard" [] => do
    -- What was written to a stream cannot be taken back.
    if let .stream _ := o then return (o,con "Failed",con "Works")
    return (← o.clear,con "Done",con "Works")
  | _ => throw "nobody can answer this"

private def loop (opts : Options) (c : Connected) (m : Machines) (arg : String) : Run UInt32 := do
  let put := fun ty x => ok (m.put c.own ty x)
  let input ← match opts.source with
    | some p => IO.FS.Stream.ofHandle <$> IO.FS.Handle.mk p .read
    | none => IO.getStdin
  let old ← match opts.target with | some p => contents p | none => pure .empty
  let mut o ← match opts.target with
    | some p => (Output.file (p ++ ".yuta-part") p none).ready
    | none => Output.stream <$> IO.getStdout
  -- The model's files, step by step, and what the input has handed over.
  let mut world := con "Files" [.bytes .empty,con "0",.bytes .empty,.bytes old,con "Well"]
  let mut read := ByteArray.empty
  let mut same := true
  let mut steps := 0
  try
    let mut s ← ok (m.call "Tool.start" [← put "Bytes" (.bytes arg.toUTF8)])
    repeat
      match ← ok do m.get c.own "Turn" (m.look (← m.call "Tool.turn" [s])) with
      | .con "Ask" [q] =>
        let (o',reply,choice) ← answer input o opts.chunk (if steps == opts.step then opts.fault else .none) q
        o := o'
        steps := steps+1
        if opts.model then
          if let .con "Got" [.bytes b] := reply then read := read ++ b
          let r ← ok do m.get c.own "Answered" (m.look (← m.call "World.act" [← m.put c.own "Files" world,← m.put c.own "Request" q,← m.put c.own "Choice" choice]))
          let .con _ [r,f] := r | throw "the model gives no answer"
          same := same && r == reply
          world := f
        s ← ok (m.call "Tool.next" [s,← put "Reply" reply])
      | .con "Stop" [.byte n] =>
        if opts.model then
          if let .file temp target _ := o then
            let .con _ [a,_,b,d,_] := world | throw "the model has no files"
            same := same && a == .bytes read && b == .bytes (← contents temp) && d == .bytes (← contents target)
          IO.eprintln s!"{steps} steps, model {if same then "agrees" else "DIFFERS"}"
        discard <| o.clear
        return if same then n.toUInt32 else 4
      | _ => throw "not a turn"
    return 3
  catch e => discard <| o.clear; throw e

private def drive (opts : Options) (files : List String) (arg : String) : Run UInt32 := do
  let tool := (← files.mapM fun (p : String) => do ok (parse p (← IO.FS.readFile p))).flatten
  let c ← ok (connect tool)
  if opts.proved then
    let m := proved c.program (← ok (constructors c.program c.own))
    let bytes ← ok (m.eachByte c.own)
    return ← loop opts c {m with putBytes := some bytes} arg
  let k := c.program.world.env.kernel
  let s := Fast.shapes c.program.world
  let (m,es) ← ok (Fast.entries s k.families k.module.items)
  loop opts c (fast c.program s m es) arg

private def options (o : Options) : List String → Option (Options × List String)
  | "--from"::p::r => options {o with source := some p} r
  | "--to"::p::r => options {o with target := some p} r
  | "--chunk"::n::r => do options {o with chunk := ← n.toNat?} r
  | "--proved"::r => options {o with proved := true} r
  | "--model"::r => options {o with model := true} r
  | "--fault"::k::n::r => do
    let fault ← match k with | "fail" => some .fail | "half" => some .half | "lost-done" => some .lostDone | "lost-not" => some .lostNot | _ => none
    options {o with fault, step := ← n.toNat?} r
  | r => if r.any (·.startsWith "--") && (r.headD "").startsWith "--" then none else some (o,r)

def main (args : List String) : IO UInt32 := do
  -- The text of the loop, to see that it is the one in `Examples`.
  if args == ["--text"] then
    for (p,t) in texts do IO.print s!"== {p}\n{t}"
    return 0
  let (before,rest) := (args.takeWhile (· != "--"),(args.dropWhile (· != "--")).drop 1)
  let some (o,files) := options {} before | IO.eprintln "usage: host [OPTION ...] TOOL.yuta ... -- [ARGUMENT]"; return 3
  let r ← try (drive o files (rest.headD "")).run catch e => pure (.error (toString e))
  match r with
  | .ok c => return c
  | .error e => IO.eprintln e; return 3
