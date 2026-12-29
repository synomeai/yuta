import Yuta.Surface.Link
import Yuta.Surface.Compile
import Yuta.Surface.Outside

/-! `yuta-wasm OUT FILES -- NAMES`: the functions as WebAssembly in `OUT.wasm`,
and how their values are laid out in `OUT.json`. What `yuta` does not accept is
refused, with 1 and no files.

`yuta-wasm OUT FILES`: the files are a tool, what fills the Spec `Tool`. As for
`host`, the text of the loop comes from here and not from the files, and it is
all that `tool.mjs` relies on: the layout has the constructors of its types. -/
open Surface

open Surface.Wasm Surface.Wasm.Rows in
-- The same pass with only the verifier bypassed, for paired timings.
@[noinline] private def uncheckedRows (s : Compile.State) (data : Wasm.Tables) : Array Body :=
  let new := fresh s.infos s.layouts
  s.fns.mapIdx fun id f =>
    let b := f.tidy id new
    let (code,last) := backLast 1000 {views := (s.infos.getD id {}).rows} b.code b.last
    let b := many data id {b with code,last} (s.infos.getD id {})
    let (l,last) := b.last.prune
    {b with code := (prune b.code l).1, last}

private def timeRows (s : Compile.State) (data : Wasm.Tables) (verify : Bool) (n : Nat) : IO Nat := do
  let start ← IO.monoNanosNow
  let mut total := 0
  for _ in [:n] do
    let fs := if verify then Wasm.Rows.finish s.fns data s.infos s.layouts else uncheckedRows s data
    total := total + fs.size
  if total != n*s.fns.size then throw (IO.userError "missing bodies")
  return (← IO.monoNanosNow) - start

open Surface.Wasm Surface.Wasm.Rows in
private def measureRows (path : String) (names : List String) (s : Compile.State) (data : Wasm.Tables) : IO Unit := do
  let new := fresh s.infos s.layouts
  let checks := s.fns.mapIdx fun i f => audit (f.tidy i new) (s.infos.getD i {})
  if let some n ← IO.getEnv "YUTA_ROWS_BENCH" then
    for i in [:12] do
      let a ← timeRows s data (i%2 == 1) n.toNat!
      let b ← timeRows s data (i%2 == 0) n.toNat!
      let (off,on) := if i%2 == 1 then (b,a) else (a,b)
      IO.println s!"{off} {on}"
  IO.FS.withFile path .append fun h =>
    h.putStrLn s!"{(checks.filter (!·)).size} {checks.size} {String.intercalate " " names}"

private abbrev Run := ExceptT String IO
private def ok (x : Except String α) : Run α := MonadExcept.ofExcept x

private def write (out : String) {all : List Module} (checked : CheckedWorld build all) (names : List String) : Run Unit := do
  let start ← IO.monoNanosNow
  let (code,layout) ← ok (Compile.named checked names)
  let elapsed := (← IO.monoNanosNow) - start
  if (← IO.getEnv "YUTA_BUILD_TIME").isSome then IO.println s!"compile_ns {elapsed}"
  if let some path ← IO.getEnv "YUTA_ROWS_AUDIT" then
    let ctx ← ok (Compile.world checked.world)
    let ctx := {ctx with names := ← names.mapM fun name => do
      let some e := checked.world.fns.lookup name | throw s!"no function {name}"
      let .done f := e.state | throw s!"nothing fills {name}"
      let some i := ctx.names.lookup f.key | throw s!"{name} has no code"
      return (name,i)}
    let (_,s) ← ok (((Compile.exported names).run ctx).run {})
    measureRows path names s ⟨ctx.dataStart,s.data⟩
  IO.FS.writeBinFile (out ++ ".wasm") code
  IO.FS.writeFile (out ++ ".json") layout

private def go (out : String) (files : List String) (names : Option (List String)) : Run Unit := do
  let given := (← files.mapM fun (p : String) => do ok (parse p (← IO.FS.readFile p))).flatten
  match names with
  | some names => write out (release (← ok (certify build (← ok (Choose.decided given))))) names
  | none => write out (← ok (Outside.connect given)).program.toCheckedWorld Outside.exports

def main (args : List String) : IO UInt32 := do
  let out::rest := args | do IO.eprintln "yuta-wasm OUT FILES [-- NAMES]"; return 2
  let names := if rest.contains "--" then some ((rest.dropWhile (· != "--")).drop 1) else none
  match ← (go out (rest.takeWhile (· != "--")) names).run with
  | .ok () => return 0
  | .error e => IO.eprintln e; return 1
