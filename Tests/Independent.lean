import Lean

/-! Run after `lake build Yuta`. Only use modules whose full import closure stays
within the mathematical kernel and Lean's libraries. Check the actual imported
environment again before collecting the axioms used by its theorems. -/
open Lean

namespace Independent

def library (m : Name) := [`Init, `Lean, `Std].contains m.getRoot

def candidates : IO (Array Name) := do
  let mut modules := #[]
  for entry in ← System.FilePath.readDir "Yuta" do
    if entry.fileName.startsWith "Kernel_" && entry.path.extension == some "lean" then
      let header ← parseImports' (← IO.FS.readFile entry.path) entry.path.toString
      let name := Name.str `Yuta (entry.path.fileStem.getD "")
      modules := modules.push (name, header.imports.map (·.module))
  let mut ready : NameSet := {}
  repeat
    let mut changed := false
    for (name, deps) in modules do
      if !ready.contains name && deps.all (fun m => library m || ready.contains m) then
        ready := ready.insert name
        changed := true
    unless changed do break
  let others := modules.filterMap fun (name, _) => if ready.contains name then none else some name
  IO.println s!"{modules.size - others.size}/{modules.size} kernel modules independent of other project layers"
  IO.println s!"Other modules: {others.qsort Name.quickLt}"
  for m in [`Yuta.Kernel_Information, `Yuta.Kernel_LeastSystem, `Yuta.Kernel_History,
            `Yuta.Kernel_TypingSubstitution, `Yuta.Kernel_UsageSubstitution,
            `Yuta.Kernel_ContextStrengthening, `Yuta.Kernel_RootReduction,
            `Yuta.Kernel_AcceptanceReconstruction, `Yuta.Kernel_Closure_Agreement] do
    unless ready.contains m do throw <| IO.userError s!"Unexpected dependencies: {m}"
  return ready.toList.toArray

def audit (modules : Array Name) : CoreM Nat := do
  let env ← getEnv
  for m in env.header.moduleNames do
    unless library m || modules.contains m do throwError "unexpected module: {m}"
  let mut checked : Nat := 0
  for (name, info) in env.constants do
    unless info.isTheorem do continue
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]!.getRoot == `Yuta do continue
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
    checked := checked + 1
  if checked == 0 then throwError "no theorems found"
  return checked

end Independent

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules ← Independent.candidates
  -- Load Lean’s precomputed axiom tables for these local build artifacts.
  unsafe enableInitializersExecution
  let env ← importModules (modules.map fun m => {module := m}) {} (loadExts := true)
  let (n, _) ← (Independent.audit modules).toIO {fileName := "", fileMap := default} {env}
  IO.println s!"Checked axioms of {n} theorem declarations"
