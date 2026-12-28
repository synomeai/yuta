import Yuta.Surface.Compile
import Yuta.Surface.Link

/- Count successful Rows.many rewrites before pruning, Pool and Deep duplicate bodies.
   Like Tests/Host/Wasm.lean, compile the exact list of requested exports. -/
open Surface Surface.Wasm Surface.Wasm.Rows

private def countMany (all : List Module) (names : List String) : Except String Nat := do
  let checked := release (← certify build all)
  let ctx ← Compile.world checked.world
  let ctx := {ctx with names := ← names.mapM fun name => do
    let some e := checked.world.fns.lookup name | throw s!"no function {name}"
    let .done f := e.state | throw s!"nothing fills {name}"
    let some i := ctx.names.lookup f.key | throw s!"{name} has no code"
    return (name,i)}
  let (_,s) ← (((Compile.exported names).run ctx).run {})
  let new := fresh s.infos s.layouts
  let data : Tables := ⟨ctx.dataStart,s.data⟩
  let mut n := 0
  for id in [:s.fns.size] do
    let info := s.infos.getD id {}
    let b := checkedBack (s.fns[id]!.tidy id new) info
    if (many data id b info).locals > b.locals then n := n + 1
  return n

def main (args : List String) : IO Unit := do
  let [files,names] := args.splitOn "--" | throw (IO.userError "FILES -- NAMES")
  let all ← files.mapM fun (path : String) => do IO.ofExcept (parse path (← IO.FS.readFile path))
  IO.println (← IO.ofExcept (countMany all.flatten names))
