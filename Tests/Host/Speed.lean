import Yuta.Surface.Fast
import Yuta.Surface.Reread
import Yuta.Surface.Feed
/-! UK-H48. Counting a file with the two machines. -/
open Surface UK2
private def ok (x : Except String α) : IO α := IO.ofExcept x
def main (args : List String) : IO Unit := do
  let (path,rest) := (args.head!,args.tail!)
  let (chunk,files) := (rest.head!.toNat!,rest.tail!)
  let t0 ← IO.monoMsNow
  let all := (← files.mapM fun (p : String) => do ok (parse p (← IO.FS.readFile p))).flatten
  let b ← ok (build all)
  ok (Reread.everything all b)
  let t1 ← IO.monoMsNow
  let w := b.world
  let k := w.env.kernel
  let s := Fast.shapes w
  let (m,es) ← ok (Fast.entries s k.families k.module.items)
  let names := w.env.log.filterMap fun (e,_) => match e with | .const n _ _ => some n | _ => none
  let t2 ← IO.monoMsNow
  for (n,e) in names.zip es.toList do if let some o := e.way then IO.println s!"{n}: {match o with | .add .. => "add" | .plus .. => "plus" | .flip .. => "flip" | .step .. => "step"}"
  let get := fun n => ((names.zip es.toList).lookup n).getD default |>.value
  let list := (s.findIdx? fun x => x.kind matches .list ..).getD 0
  let data ← IO.FS.readBinFile path
  let mut st := get "Count.none"
  let f := get "Count.count"
  let t3 ← IO.monoMsNow
  let mut i := 0
  while i < data.size do
    let g ← ok (Fast.enter m limit f (.piece list (data.extract i (i+chunk)) 0))
    st ← ok (Fast.enter m limit g st)
    i := i+chunk
  let t4 ← IO.monoMsNow
  let out := match st with | .node _ _ [.num _ a,.num _ b,.num _ c,_] => s!"{a} {b} {c}" | _ => "?"
  IO.println s!"{out}; check {t1-t0} ms, load {t2-t1} ms, run {t4-t3} ms"
  -- The machine of `yuta --run` on the beginning of the file, and this one on the same.
  let n := min data.size 20000
  let fed := fun key => do
    let some e := w.fns.lookup key | throw (IO.userError key)
    let .done g := e.state | throw (IO.userError key)
    ok (Fed.load k (.global g.key) g.ty)
  let (g,z) := ((← fed "Count.count").value,(← fed "Count.none").value)
  let small ← ok (Fast.unpack s m (.piece list (data.extract 0 n) 0))
  let t5 ← IO.monoMsNow
  let old ← ok do Machine.enter (Machine.evalAt limit) (← Machine.enter (Machine.evalAt limit) g small) z
  let t6 ← IO.monoMsNow
  let new ← ok do Fast.enter m limit (← Fast.enter m limit f (.piece list (data.extract 0 n) 0)) (get "Count.none")
  let t7 ← IO.monoMsNow
  let agree := Fast.same (← ok (Fast.pack s m old)) new
  IO.println s!"{n} bytes: {t6-t5} ms before, {t7-t6} ms now, {if agree then "the same" else "DIFFERENT"}"
