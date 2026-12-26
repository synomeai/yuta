import Yuta.Surface.Link
import Yuta.Surface.Reread
import Yuta.Surface.Feed

/-! UK-H41. The loop outside the kernel. A checked program is a state, a
question for each state, and the next state for each reply. This loop asks,
does what is asked to real files, and gives the reply back. Each function is
checked once and then applied to values (`Fed.apply`), with no text in between. The kernel and the
machine of `yuta --run` know nothing about files.

Afterwards the choices the outside made are given to the model, and the files
of the model are compared with the real ones. -/
open Surface

private abbrev Run := ExceptT String IO
private def ok (x : Except String α) : Run α := MonadExcept.ofExcept x

/-- An accepted function of the program. -/
private def fn (w : World) (key : String) : Run (Fed w.env.kernel) := do
  let some e := w.fns.lookup key | throw s!"no function {key}"
  let .done f := e.state | throw s!"{key} is not finished"
  ok (Fed.load _ (.global f.key) f.ty)

/-- A term written at the type of the first argument of `key`. The kernel checks it. -/
private def written (w : World) (key text : String) : Run (Fed w.env.kernel) := do
  let some e := w.fns.lookup key | throw s!"no function {key}"
  let .done f := e.state | throw s!"{key} is not finished"
  let .pi _ _ a _ ← ok (UK2.compute f.ty) | throw s!"{key} takes nothing"
  let (x,_) ← ok ((do full (← check {mods := e.scope} (← parseTerm text) a) : M UK2.Expr).run w)
  ok (Fed.load _ x a)

/-- What the loop applies. -/
structure Tools (d : Kernel) where
  (ask next eof done failed silent works quietI quietO : Fed d)
  (more got hands breaks after : Fed d)
  nil : Fed d
  bytes : Array (Fed d)

private def byteText (b : UInt8) : String :=
  let bit := fun i => if (b.toNat >>> i) % 2 == 1 then "1" else "0"
  s!"B({", ".intercalate ([7,6,5,4,3,2,1,0].map bit)})"
/-- What goes wrong, on purpose, and at which question. -/
inductive Fault where
  | none | fail | half | lostDone | lostNot
  deriving BEq

private def Tools.put (t : Tools d) (b : ByteArray) : Run (Fed d) :=
  b.data.foldrM (fun x r => ok do (← t.more.apply (t.bytes.getD x.toNat t.nil)).apply r) t.nil

/-- The constructor at the top, by its place in the declaration, and what it holds. -/
private def top (w : World) (ty : String) : Machine.Value → Run (String × List Machine.Value)
  | .node _ j xs => do
    let some (d,_) := w.types.lookup ty | throw s!"no type {ty}"
    let some c := (d.ctors.getD [])[j]? | throw "unknown constructor"
    return (c.name,xs)
  | _ => throw s!"not a {ty}"

/-- `End` is 0 and `More` is 1, `0` is 0 and `1` is 1. -/
private partial def bytes (v : Machine.Value) (out : ByteArray := .empty) : Except String ByteArray :=
  match v with
  | .node _ 0 [] => return out
  | .node _ 1 [.node _ 0 bits,r] => do
    let n ← bits.foldlM (init := 0) fun n b => match b with
      | .node _ j [] => pure (2*n+j)
      | _ => throw "not a bit"
    bytes r (out.push (UInt8.ofNat n))
  | _ => throw "not bytes"

structure Outside where
  source : IO.FS.Handle
  temp : IO.FS.Handle
  tempPath : String
  target : String
  chunk : Nat
  read : ByteArray := .empty

private def attempt (act : IO Unit) : IO Bool := do try act; return true catch _ => return false

/-- Does one question to the real files. Returns the reply and the choice it was. -/
private def answer (w : World) (t : Tools d) (o : Outside) (fault : Fault) (q : Machine.Value) : Run (Outside × Fed d × Fed d) := do
  let breaks := fun (b : ByteArray) => do ok (t.breaks.apply (← t.put b))
  match ← top w "World.Request" q with
  | ("Read",[]) =>
    if fault != .none then return (o,t.failed,← breaks .empty)
    let some b ← (try some <$> o.source.read o.chunk.toUSize catch _ => pure none : IO (Option ByteArray))
      | return (o,t.failed,← breaks .empty)
    if b.isEmpty then return (o,t.eof,t.works)
    let v ← t.put b
    return ({o with read := o.read ++ b},← ok (t.got.apply v),← ok (t.hands.apply v))
  | ("Append",[b]) =>
    let b ← ok (bytes b)
    let some' := if fault == .none then b else b.extract 0 (b.size/2)
    let fine ← attempt (do o.temp.write some'; o.temp.flush)
    if fine && fault == .none then return (o,t.done,t.works)
    return (o,t.failed,← breaks (← IO.FS.readBinFile o.tempPath))
  | ("Commit",[]) =>
    let go := attempt (IO.FS.rename o.tempPath o.target)
    let no := do return (o,t.failed,← ok (t.hands.apply t.nil))
    match fault with
    | .none => if ← go then return (o,t.done,t.works) else no
    | .lostDone => if ← go then return (o,t.silent,t.quietI) else return (o,t.silent,t.quietO)
    | .lostNot => return (o,t.silent,t.quietO)
    | _ => no
  | ("Discard",[]) =>
    discard <| attempt (IO.FS.removeFile o.tempPath)
    return (o,t.done,t.works)
  | (q,_) => throw s!"nobody can answer {q}"

private def contents (p : String) : IO ByteArray := do if ← System.FilePath.pathExists p then IO.FS.readBinFile p else return .empty

private def drive (files : List String) (source target : String) (chunk : Nat) (fault : Fault) (at_ : Nat) : Run UInt32 := do
  let all := (← files.mapM fun (p : String) => do MonadExcept.ofExcept (parse p (← IO.FS.readFile p))).flatten
  let b ← MonadExcept.ofExcept (build all)
  unless b.owed.isEmpty do throw "unfinished"
  -- Only a term fills a hole. The outside never does, so nothing is assumed of it here.
  if let h::_ := openHoles all then throw s!"nothing fills {h.2}"
  MonadExcept.ofExcept (Reread.everything all b)
  let w := b.world
  let reply := written w "Make.reply"
  let choice := written w "Make.choice"
  let t : Tools w.env.kernel := {
    ask := ← fn w "Copy.ask", next := ← fn w "Copy.next"
    eof := ← reply "Eof", done := ← reply "Done", failed := ← reply "Failed", silent := ← reply "Silent"
    works := ← choice "Works", quietI := ← choice "Quiet(1)", quietO := ← choice "Quiet(0)"
    more := ← fn w "Make.more", got := ← fn w "Make.got", hands := ← fn w "Make.hands", breaks := ← fn w "Make.breaks", after := ← fn w "Make.after"
    nil := ← written w "Make.got" "End"
    bytes := ← (Array.range 256).mapM fun i => written w "Make.more" (byteText (UInt8.ofNat i)) }
  let old ← contents target
  let tempPath := target ++ ".yuta-part"
  -- Fails when the file is already there: it must be ours alone.
  let temp ← IO.FS.Handle.mk tempPath .writeNew
  let mut o : Outside := {source := ← IO.FS.Handle.mk source .read,temp,tempPath,target,chunk}
  let start ← fn w "Copy.start"
  let mut s := start
  let mut choices ← written w "Make.after" "Now"
  let mut steps := 0
  let started ← IO.monoMsNow
  repeat
    match ← top w "Copy.Ask" (← ok (t.ask.apply s)).value with
    | ("Next",[q]) =>
      let (o',reply,choice) ← answer w t o (if steps == at_ then fault else .none) q
      o := o'
      choices ← ok do (← t.after.apply choices).apply choice
      s ← ok do (← t.next.apply s).apply reply
      steps := steps+1
    | ("Stop",[r]) =>
      let (r,_) ← top w "Copy.Result" r
      let took := (← IO.monoMsNow) - started
      let old ← t.put old
      let begin_ ← ok ((← fn w "Make.from").apply start)
      let begin_ ← ok (begin_.apply old)
      let model ← ok ((← fn w "Safe.run").apply begin_)
      let m ← ok (model.apply choices)
      let .node _ _ [_,.node _ _ [read,_,part,goal]] := m.value | throw "unexpected model"
      let same := (← ok (bytes read)) == o.read
        && (← ok (bytes part)) == (← contents tempPath)
        && (← ok (bytes goal)) == (← contents target)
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
