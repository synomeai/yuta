import Tests.WasmMemoryCold
import Yuta.Surface.Compile
import Yuta.Surface.Link
import Tests.WasmMemoryTable
import Yuta.Surface.WasmMemory.BorrowCheck
import Tests.WasmMemoryBorrow
import Yuta.Surface.WasmMemory.BorrowReturn
import Yuta.Surface.WasmMemory.Branches

open Surface Surface.Wasm Memory.Path.LinearIR.Rows.Multi
-- Remove unsuccessful entries and recheck all remaining callers, including
-- recursive components. The final pass constructs both table proofs.
def closedCount (lib : String) (make : Array (Option Pool.Signature) → Workers)
    (unpack : UnpackTable) (initial : Array (Option Pool.Signature)) : IO Nat := do
  let mut fns := initial
  for pass in [:initial.size+1] do
    let w := make fns
    let mut changed := false
    for (sg,i) in w.fns.toList.zipIdx do
      let some sig := sg | continue
      match Coverage.worker w i sig with
      | .ok _ => pure ()
      | .error why =>
        IO.println s!"  {lib} excluded worker {i} (pass {pass}): {why}"
        fns := fns.setIfInBounds i none
        changed := true
    unless changed do
      let _ ← IO.ofExcept (Coverage.checkedWorkers w)
      let _ ← IO.ofExcept (Coverage.checkedUnpack unpack w.abi)
      return (fns.filter Option.isSome).size
  throw (IO.userError "table did not stabilize")

-- Check the numbered workers, using the metadata of their originals.
def inspectFile (lib : String) (names : List String) : IO (Nat × Nat × Nat × Nat × Nat × Nat × Bool) := do
  -- A function named in a specification belongs to the part that defines it.
  let owner := fun n => if lib == "Count" then "TapeOps" else if (lib,n) == ("Desk","clear") then "DeskOps" else lib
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
  let (ex,s) ← IO.ofExcept (((Compile.exported (names.map (fun n => owner n ++ "." ++ n))).run w).run {})
  IO.ofExcept (Compile.validateOutput w.dataStart w s)
  let fs := Rows.finish s.fns ⟨w.dataStart,s.data⟩ s.infos s.layouts
  let defs := s.layouts.map fun (k,rs) => (k,rs.map fun r => r.map IR.Kind.root)
  let report ← IO.ofExcept (Pool.specialize fs ex s.infos s.layouts)
  let fns := report.originals.mapIdx fun i j =>
    if report.plans[i]?.join.isSome then Pool.ownership s.infos[j]! else none
  let captures := s.infos.map fun m => if m.unpack then some (m.sig.captures.map IR.Kind.root) else none
  let signatures := report.originals.map fun j => s.infos[j]!.sig
  match BorrowCoverage.allOrdinary s.layouts fs s.infos with
  | .ok _ => IO.println s!"{lib} closed before specialization ({fs.size})"
  | .error why => IO.println s!"{lib} open before specialization: {why}"
  -- Remove types with erased pointer fields, including transitive ones.
  let schema : Borrow.Schema := ⟨s.layouts,signatures⟩
  let mut keys := s.layouts.map Prod.fst
  for _ in [:keys.length] do
    keys := keys.filter fun key => (s.layouts.lookup key).any fun rows =>
      rows.all fun row => row.all (Borrow.covered keys)
  unless Borrow.complete schema keys do throw (IO.userError "result shapes")
  let mut recovered := 0
  let mut borrowed := 0
  for (info,i) in s.infos.toList.zipIdx do
    match (Borrow.check s.layouts signatures info report.bodies[i]! *>
        BorrowCoverage.body ⟨s.layouts,signatures⟩ info report.bodies[i]!) with
    | .ok _ => borrowed := borrowed+1
    | .error why => IO.println s!"  {lib} ordinary {i}: {why}, rows={info.rows.length}, tables={info.tables.length}"
  IO.println s!"{lib} {borrowed}/{s.infos.size} ordinary"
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
    if ts.info.sig.result.all (Borrow.covered keys) then recovered := recovered+1
    else IO.println s!"  {lib} {i} checking erased result provenance"
    match Coverage.classify ts i f with
    | .ok _ => typed := typed+1
    | .error msg => IO.println s!"FAIL {lib} {i} (original {j}) {msg}"
  let mk := fun fns => ({
    defs, fns, captures
    body := fun i => report.bodies[i]?.getD default
    ctx := fun i => ⟨s.infos[report.origin i]?.getD {},report.plans[i]?.join.getD ⟨[]⟩,
      Workers.unused,{}⟩
    abi := Coverage.targets {defs,fns,captures}
    sharedField := MixedCoverage.field schema } : Workers)
  let full := mk fns
  let _ ← IO.ofExcept (Coverage.checkedWorkers full (fun i => Coverage.inputs (full.types i)))
  let _ ← IO.ofExcept (Coverage.checkedUnpack ⟨report.bodies,s.infos⟩ full.abi)
  let closed ← closedCount lib mk ⟨report.bodies,s.infos⟩ fns
  let shared := fun i => if closed == accepted then [] else Coverage.inputs (full.types i)
  let _ ← IO.ofExcept (Coverage.checkedWorkers full shared)
  let _ ← IO.ofExcept (BorrowCoverage.forwarding full shared)
  IO.println s!"{lib} {recovered}/{accepted} results closed by shape"
  IO.println s!"{lib} {typed}/{accepted} workers, closed with shared inputs {accepted}, closed without {closed}, empty env {noShared}, empty env + no nested calls {tailOnly}, direct reuse {reused}"
  unless MixedCoverage.replay fs ex s.infos schema report do throw (IO.userError s!"{lib} replay")
  let mut mixed := !ex.isEmpty
  let m : Mixed.Image := ⟨full,⟨report.bodies,s.infos⟩,schema,shared,keys⟩
  let mut proven := 0
  for (sg,i) in fns.toList.zipIdx do
    if sg.isSome then
      let f := signatures[i]!
      let _ ← IO.ofExcept (MixedCoverage.returns m i f.args f.result)
      proven := proven + 1
  unless proven == accepted do throw (IO.userError "worker results")
  for (_,i) in ex do
    unless schema.signatures[i]?.any (·.role == .entry) && fns[i]?.join.isNone do mixed := false
  match MixedCoverage.certify m (MixedCoverage.projection schema) (MixedCoverage.compatible schema) with
  | .ok proof =>
    let mut starts := 0
    for (_,i) in ex do
      if (MixedCoverage.launch m proof.down i).isOk then starts := starts+1
    IO.println s!"{lib} {starts}/{ex.length} concrete cold entries"
    if starts == 0 then throw (IO.userError s!"{lib} no concrete entry")
  | .error why =>
    mixed := false
    IO.println s!"  {lib} mixed failure {why}"
  IO.println s!"{lib} replay ok, mixed {mixed}"
  return (report.bodies.size,accepted,typed,closed,borrowed,recovered,mixed)

def main : IO Unit := do
  let mut tables := 0
  let mut bodies := 0
  let mut total := 0
  let mut ordinary := 0
  let mut results := 0
  let mut closed := 0
  let mut candidates := 0
  let mut typed := 0
  for (lib,ns) in [("Pool",["bench","cycle","remove","seed","shared"]),
      ("Forest",["tree","heaps","two","cells","mutual"]),
      ("Reuse","spin twins twice read delayed force together erased bench churn grow shift vary alternate".splitOn " "),
      ("Once",["bench"]),("Opened",["main"]),("Target",["main","twice"]),("Copied",["main"]),
      ("Count",["size","turn","add","close"]),("Desk",["write","read","clear","copy"]),
      ("Handler",["busy","open"]),("LinearMerge",["le","run"])] do
    let (n,k,t,c,b,r,mixed) ← inspectFile lib ns
    if mixed then
      tables := tables+1
      bodies := bodies+n
    ordinary := ordinary+b
    results := results+r
    closed := closed+c
    total := total+n
    candidates := candidates+k
    typed := typed+t
  IO.println s!"{total} bodies, {candidates} accepted workers, {typed} closed with checked forwarding, {closed} closed without"
  IO.println s!"{ordinary}/{total-candidates} ordinary bodies passed static checks"
  IO.println s!"{results}/{candidates} worker results closed by shape, {candidates-results} more by provenance"
  IO.println s!"{tables}/11 mixed tables, {bodies}/{total} bodies in complete tables"
  unless tables == 10 && bodies == 105 do throw (IO.userError "mixed coverage")
  unless candidates == typed do throw (IO.userError "uncovered worker")
