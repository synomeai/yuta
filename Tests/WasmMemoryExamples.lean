import Yuta.Surface.Compile
import Yuta.Surface.Link
import Tests.WasmMemoryCoverage
import Yuta.Surface.WasmMemory.Branches

open Surface Surface.Wasm
-- Check the numbered workers, using the metadata of their originals.
def inspectFile (lib : String) (names : List String) : IO (Nat × Nat × Nat) := do
  let host := ["Pool","Forest","Reuse","Once"].contains lib
  let dir := if host then "Tests/Host/" else if ["Opened","Target","Copied"].contains lib then
    "Tests/WasmMemoryInputs/" else "Examples/"
  let deps := if host then ["Examples/Word/Word.yuta"] ++
    (if lib == "Reuse" then ["Examples/Word/Bytes.yuta"] else []) else []
  let mut all := []
  for file in deps ++ [dir ++ lib ++ ".yuta"] do
    all := all ++ (← IO.ofExcept (Surface.parse file (← IO.FS.readFile file)))
  let checked := release (← IO.ofExcept (certify build all))
  let w ← IO.ofExcept (Compile.world checked.world)
  let (ex,s) ← IO.ofExcept (((Compile.exported (names.map (fun n => lib ++ "." ++ n))).run w).run {})
  IO.ofExcept (Compile.validateOutput w.dataStart w s)
  let fs := Rows.finish s.fns ⟨w.dataStart,s.data⟩ s.infos s.layouts
  let defs := s.layouts.map fun (k,rs) => (k,rs.map fun r => r.map IR.Kind.root)
  let report ← IO.ofExcept (Pool.specialize fs ex s.infos s.layouts)
  let fns := report.originals.mapIdx fun i j =>
    if report.plans[i]?.join.isSome then Pool.ownership s.infos[j]! else none
  let captures := s.infos.map fun m => if m.unpack then some (m.sig.captures.map IR.Kind.root) else none
  let mut accepted := 0
  let mut noShared := 0
  let mut tailOnly := 0
  let mut reused := 0
  let mut typed := 0
  for (f,i) in report.bodies.toList.zipIdx do
    let some plan := report.plans[i]?.join | continue
    let j := report.originals[i]!
    let ts : Pool.Types := {defs,info := s.infos[j]!,fns,captures}
    let some sig := fns[i]?.join | throw (IO.userError "missing worker signature")
    let .ok cert := Pool.localPlan ts i f sig | throw (IO.userError s!"{lib} {i} recheck")
    unless cert.plan.sites == plan.sites do throw (IO.userError "different sites")
    let tasks := Memory.Path.tasks (f.code,f.last)
    unless Memory.Path.nonemptyBranches 128 tasks do throw (IO.userError "empty or deep switch")
    let .ok a := Pool.Facts.bindRow {} (List.range f.params) sig.args | throw (IO.userError "bindRow")
    unless Memory.Path.LinearIR.Rows.Multi.attach (List.range f.params) sig.args [] == some a.roots do
      throw (IO.userError "entry roots")
    if (Coverage.synth (Coverage.targets ts) ts [] 128 a [] tasks).isOk then noShared := noShared+1
    if (Coverage.synth {} ts [] 128 a [] tasks).isOk then tailOnly := tailOnly+1
    if ts.info.sig.role == .recursive && (Reuse.plan fs[j]! ts.info).isSome then reused := reused+1
    accepted := accepted+1
    match Coverage.classify ts i f with
    | .ok _ => typed := typed+1
    | .error msg => IO.println s!"FAIL {lib} {i} (original {j}) {msg}"
  IO.println s!"{lib} {typed}/{accepted} workers, empty env {noShared}, empty env + no nested calls {tailOnly}, direct reuse {reused}"
  return (report.bodies.size,accepted,typed)

def main : IO Unit := do
  let mut total := 0
  let mut candidates := 0
  let mut typed := 0
  for (lib,ns) in [("Pool",["bench","cycle","remove","seed","shared"]),
      ("Forest",["tree","heaps","two","cells","mutual"]),
      ("Reuse","spin twins twice read delayed force together erased bench churn grow shift vary alternate".splitOn " "),
      ("Once",["bench"]),("Opened",["main"]),("Target",["main","twice"]),("Copied",["main"]),
      ("Count",["size","turn","add","close"]),("Desk",["write","read","clear","copy"]),
      ("Handler",["busy","open"]),("LinearMerge",["le","run"])] do
    let (n,k,t) ← inspectFile lib ns
    total := total+n
    candidates := candidates+k
    typed := typed+t
  IO.println s!"{total} bodies, {candidates} accepted workers, {typed} typed"
  unless candidates == typed do throw (IO.userError "uncovered worker")
