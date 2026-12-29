import Tests.WasmMemoryCold
import Yuta.Surface.Compile
import Yuta.Surface.Link
open Surface Surface.Wasm Memory.Path.LinearIR.Rows.Multi
def inspectFile (lib : String) (names : List String) : IO (Nat × Nat × Nat × Nat × Bool) := do
  -- A function named in a specification belongs to the part that defines it.
  let owner := fun n => if lib == "Pairs" then "PairsOps" else if lib == "Count" then "TapeOps" else if (lib,n) == ("Desk","clear") then "DeskOps" else lib
  let host := ["Pool","Forest","Reuse","Once"].contains lib
  let dir := if host then "Tests/Host/" else if ["Opened","Target","Copied","Wide"].contains lib then
    "Tests/WasmMemoryInputs/" else "Examples/"
  let deps := if host then ["Examples/Word/Word.yuta"] ++
    (if lib == "Reuse" then ["Examples/Word/Bytes.yuta"] else []) else []
  let mut all := []
  for file in deps ++ [dir ++ lib ++ ".yuta"] do
    all := all ++ (← IO.ofExcept (Surface.parse file (← IO.FS.readFile file)))
  let checked := release (← IO.ofExcept (certify build all))
  let w ← IO.ofExcept (Compile.world checked.world)
  let (ex,s) ← IO.ofExcept (((Compile.exported (names.map (fun n => owner n ++ "." ++ n))).run w).run {})
  IO.ofExcept (Compile.validateOutput w.dataStart w s)
  let fs := Rows.finish s.fns ⟨w.dataStart,s.data⟩ s.infos s.layouts
  let x : PoolCheck.Input := ⟨fs,ex,s.infos,s.layouts⟩
  let sel ← IO.ofExcept (PoolCheck.select x)
  let m := PoolCheck.image x sel.report
  unless sel.verdict.globalError.isNone do throw (IO.userError s!"{lib} table")
  let direct := fs.mapIdx fun i f => s.infos[i]?.any fun info =>
    info.sig.role == .recursive && (Reuse.plan f info).isSome
  let assessment := PoolCheck.assess sel direct
  let a := PoolCheck.region assessment.bad sel.report.bodies.size
  if ok : assessment.valid = true then
    have _ := PoolCheck.checkedOn sel (a := a) ok
    let omitted := ex.filterMap fun (name,i) => if a.has i then none else some name
    -- Reuse in place is outside the proof.
    unless omitted.length == (if lib == "Reuse" then 6 else if lib == "Wide" then 2 else 0) do throw (IO.userError "entry coverage")
    IO.println s!"{lib} {ex.length-omitted.length}/{ex.length} entries, excluded {omitted}"
  else throw (IO.userError "region")
  let mut ordinary := 0
  for (err,i) in sel.verdict.errors.toList.zipIdx do
    if let some why := err then IO.println s!"{lib} {i} {why}"
    if i < fs.size && err.isNone then ordinary := ordinary+1
    if i ≥ fs.size && err.isSome then throw (IO.userError "unchecked worker")
  let workers := sel.report.bodies.size - fs.size
  IO.println s!"{lib} {ordinary}/{fs.size} ordinary, {workers} workers, {sel.removed.size} removed"
  if ok : sel.verdict.accepted = true then
    let mut starts := 0
    for (name,i) in ex do
      -- No row exists in an empty memory.
      if name == "Wide.turn" then continue
      let _ ← IO.ofExcept (MixedCoverage.launch m (PoolCheck.selected sel ok) i)
      starts := starts+1
    return (sel.report.bodies.size,workers,ordinary,starts,true)
  return (sel.report.bodies.size,workers,ordinary,0,false)

-- Exercise the command that actually embeds the reuse statistics.
def sharedFields : IO Unit := IO.FS.withTempDir fun dir => do
  let cli := ".lake/build/bin/yuta"
  let src := "Tests/WasmMemoryInputs/Fallback.yuta"
  let out := (dir / "fallback").toString
  let _ ← IO.Process.run {cmd := cli,args := #["build",src,"--",out,"--","Fallback.main"]}
  let script ← IO.FS.readFile out
  unless script.contains "\"workers\": 1" && script.contains "\"removed\":[]" do
    throw (IO.userError "shared field disabled reuse")
  let check := "const code=require('fs').readFileSync(process.argv[1],'utf8');" ++
    "const b=Buffer.from(code.match(/Buffer.from[(]'([0-9a-f]+)/)[1],'hex');" ++
    "const e=new WebAssembly.Instance(new WebAssembly.Module(b)).exports;" ++
    "const bytes=e.memory.buffer.byteLength;for(const n of [1000n,100000n]){" ++
    "e.reset();e['Fallback.main'](n);if(e.memory.buffer.byteLength!==bytes)throw Error('growth')}"
  let _ ← IO.Process.run {cmd := "node",args := #["-e",check,out]}
  for n in ["0","1","3","10"] do
    let kernel ← IO.Process.run {cmd := cli,args := #["run",src,"--","Fallback.main",n]}
    let compiled ← IO.Process.run {cmd := out,args := #[n]}
    unless kernel == compiled do throw (IO.userError s!"fallback {n}: {kernel} vs {compiled}")

  -- The executable adapter cannot encode the mutually recursive Value
  -- index. Exercise the actual specialized table before that adapter.
  let (_,workers,_,_,covered) ← inspectFile "Pairs" ["flip"]
  unless workers == 1 && covered do throw (IO.userError "uncovered flip")
  let file := "Tests/WasmMemoryInputs/SharedAfterPark.yuta"
  let name := "SharedAfterPark.main"
  let inputs := #["7"]
  let dest := (dir / name).toString
  let _ ← IO.Process.run {cmd := cli,args := #["build",file,"--",dest,"--",name]}
  let code ← IO.FS.readFile dest
  unless code.contains "\"workers\": 1" && code.contains "\"removed\":[]" &&
      code.contains "\"entries\":[]" do throw (IO.userError s!"uncovered {name}")
  let kernel ← IO.Process.run {cmd := cli,args := #["run",file,"--",name] ++ inputs}
  let compiled ← IO.Process.run {cmd := dest,args := inputs}
  unless kernel == compiled do throw (IO.userError s!"{name}: {kernel} vs {compiled}")

def main : IO Unit := do
  sharedFields
  let mut counts := (0,0,0,0,0,0)
  for (lib,ns) in [("Pool",["bench","cycle","remove","seed","shared"]),
      ("Forest",["tree","heaps","two","cells","mutual"]),
      ("Reuse","spin twins twice read delayed force together erased bench churn grow shift vary alternate".splitOn " "),
      ("Once",["bench"]),("Opened",["main"]),("Target",["main","twice"]),("Copied",["main"]),("Wide",["turn","main"]),
      ("Count",["size","turn","add","close"]),("Desk",["write","read","clear","copy"]),
      ("Handler",["busy","open"]),("LinearMerge",["le","run"])] do
    let (n,k,b,e,mixed) ← inspectFile lib ns
    let (total,workers,ordinary,starts,tables,bodies) := counts
    counts := (total+n,workers+k,ordinary+b,starts+e,tables+mixed.toNat,bodies+(if mixed then n else 0))
  let (total,workers,ordinary,starts,tables,bodies) := counts
  IO.println s!"{workers} workers, {ordinary}/{total-workers} ordinary"
  IO.println s!"{tables}/12 complete tables, {bodies}/{total} bodies, {starts} cold entries"
  unless counts == (149,46,102,28,11,109) do throw (IO.userError "IR coverage changed")
