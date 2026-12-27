import Yuta.Surface.Fast
import Yuta.Surface.Reread

/-! UK-H48. The loop outside for tools in the usual order (`Examples/Tool`), with
the machine of `Surface.Fast`. That machine has no proof yet, so this is an
experiment and `yuta --run` does not use it.

    tool-host FILE.yuta ... -- [ARGUMENT] < input -/
open Surface

private abbrev Run := ExceptT String IO
private def ok (x : Except String α) : Run α := MonadExcept.ofExcept x

/-- How much is read at once. -/
def chunk : USize := 65536

private def go (files : List String) (arg : String) : Run UInt32 := do
  let all := (← files.mapM fun (p : String) => do ok (parse p (← IO.FS.readFile p))).flatten
  let b ← ok (build all)
  unless b.owed.isEmpty do throw "unfinished"
  if let h::_ := openHoles all then throw s!"nothing fills {h.2}"
  ok (Reread.everything all b)
  let w := b.world
  let k := w.env.kernel
  let s := Fast.shapes w
  let (m,es) ← ok (Fast.entries s k.families k.module.items)
  let names := w.env.log.filterMap fun (e,_) => match e with | .const n _ _ => some n | _ => none
  let fn := fun key => do
    let some e := (names.zip es.toList).lookup key | throw s!"no function {key}"
    return e.value
  let list ← match s.findIdx? fun x => x.kind matches .list .. with
    | some i => pure i | none => throw "no list of bytes"
  -- The constructors by their names.
  let made := fun (ty c : String) => do
    let some (d,_) := w.types.lookup ty | throw s!"no type {ty}"
    let some j := (d.ctors.getD []).findIdx? (·.name == c) | throw s!"no constructor {c}"
    return j
  let reply ← ok (s.find (match k.entry (.fam "System.Reply" []) with | .fam n _ => n | _ => ""))
  let (got,eof,written,failed) := (← made "System.Reply" "Got",← made "System.Reply" "Eof",← made "System.Reply" "Written",← made "System.Reply" "Failed")
  let (read,write) := (← made "System.Request" "Read",← made "System.Request" "Write")
  let (question,answer) := (← fn "Main.question",← fn "Main.answer")
  let call := fun f x => ok (Fast.enter m UK2.limit f x)
  let mut t ← call (← fn "Main.start") (.piece list arg.toUTF8 0)
  let (input,output) := (← IO.getStdin,← IO.getStdout)
  repeat
    -- What a type takes is a field too, before the others.
    let some (j,xs) := m.out (← call question t) | throw "unexpected turn"
    let x := xs.getLastD .absent
    if j == 0 then
      let some (q,xs) := m.out x | throw "unexpected question"
      let a ← if q == read then do
          let b ← (try some <$> input.read chunk catch _ => pure none : IO (Option ByteArray))
          pure <| match b with
            | none => Fast.Value.node reply failed []
            | some b => if b.isEmpty then .node reply eof [] else .node reply got [.piece list b 0]
        else if q == write then do
          let some out := bytes m (xs.headD .absent) | throw "not bytes"
          let fine ← (try output.write out; output.flush; pure true catch _ => pure false : IO Bool)
          pure (.node reply (if fine then written else failed) [])
        else throw "nobody can answer this"
      t ← call (← call answer t) a
    else
      let some (_,xs) := m.out x | throw "unexpected end"
      let some (_,[.num _ n]) := m.out (xs.getLastD .absent) | throw "unexpected end"
      return UInt32.ofNat n
  throw "unreachable"
where
  bytes (m : Fast.Tables) (v : Fast.Value) : Option ByteArray := Id.run do
    let mut v := v
    let mut out := ByteArray.empty
    repeat
      match m.out v with
      | some (_,[]) => return some out
      | some (_,[.num _ b,r]) => out := out.push (UInt8.ofNat b); v := r
      | _ => return none
    return none

def main (args : List String) : IO UInt32 := do
  let (files,rest) := (args.takeWhile (· != "--"),(args.dropWhile (· != "--")).drop 1)
  match ← (go files (rest.headD "")).run with
  | .ok c => return c
  | .error e => IO.eprintln e; return 3
