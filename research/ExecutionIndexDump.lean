import Yuta.Surface.Link
import Yuta.Surface.Compile

open Surface Compile

def main (args : List String) : IO Unit := do
  let files := args.takeWhile (· != "--")
  let names := (args.drop files.length).tail!
  let all := (← files.mapM fun (f : String) => do IO.ofExcept (parse f (← IO.FS.readFile f))).flatten
  let checked := release (← IO.ofExcept (certify build all))
  let w ← IO.ofExcept (world checked.world)
  for e in w.entries do
    if e.way.isSome || e.table.isSome then IO.println s!"fast {e.name} way={e.way.isSome}"
  for name in names do
    let (ids,s) ← IO.ofExcept (((exported [name]).run w).run {})
    IO.println s!"{ids}"
    let fs := Wasm.Rows.finish s.fns ⟨w.dataStart,s.data⟩ s.infos s.layouts
    for i in [:fs.size] do
      IO.println s!"{i} {repr fs[i]!}"
