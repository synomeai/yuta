import Yuta.Surface.Compile
import Yuta.Surface.Link
import Tests.WasmMemoryCoverage

open Surface Surface.Wasm
-- Count the first ownership pass on lowered bodies, before worker numbering.
def inspectFile (lib : String) (names : List String) : IO (Nat × Nat × Nat) := do
  let file := "Examples/" ++ lib ++ ".yuta"
  let all ← IO.ofExcept (Surface.parse file (← IO.FS.readFile file))
  let checked := release (← IO.ofExcept (certify build all))
  let w ← IO.ofExcept (Compile.world checked.world)
  let (ex,s) ← IO.ofExcept (((Compile.exported (names.map (fun n => lib ++ "." ++ n))).run w).run {})
  let fs := Rows.finish s.fns ⟨w.dataStart,s.data⟩ s.infos s.layouts
  let defs := s.layouts.map fun (k,rs) => (k,rs.map fun r => r.map IR.Kind.root)
  let _ ← IO.ofExcept (Pool.specialize fs ex s.infos s.layouts)
  let mut candidates := 0
  let mut typed := 0
  for (f,i) in fs.toList.zipIdx do
    let ts : Pool.Types := {
      defs,info := s.infos[i]!,fns := s.infos.map Pool.ownership,
      captures := s.infos.map fun m => if m.unpack then some (m.sig.captures.map IR.Kind.root) else none}
    if (Pool.ownership ts.info).isSome then candidates := candidates+1
    let status ← match Coverage.classify ts i f with
      | .ok _ => pure "typed"
      | .error msg => pure msg
    if status == "typed" then typed := typed+1
    IO.println s!"{lib} {i} {status}"
  return (fs.size,candidates,typed)

def main : IO Unit := do
  let mut total := 0
  let mut candidates := 0
  let mut typed := 0
  for (lib,ns) in [("Count",["size","turn","add","close"]),("Desk",["write","read","clear","copy"]),
      ("Handler",["busy","open"]),("LinearMerge",["le","run"])] do
    let (n,k,t) ← inspectFile lib ns
    total := total+n
    candidates := candidates+k
    typed := typed+t
  IO.println s!"{total} bodies, {candidates} ownership candidates, {typed} typed"
