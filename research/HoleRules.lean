import research.HoleSearch
import YutaGen.Prove

/-! Untrusted B3.2k experiment. A fixed spine of unary calls. A dash means
an absent target or proof file. Each '?' is one operation hole. -/
namespace HoleRules
open HoleSearch YutaLang YutaLang.LocalProof

structure Library where
  spec : String
  impl : String
  proof : String

structure Product where
  spec : String
  impl : String
  proof : String
  path : List String

-- No global registry. The catalog is rebuilt from this provider on each run.
def paths (sigs : List Rows.Signature) (prev : Option Rows.Node) :
    List String → Search String (List String)
  | [] => pure []
  | name::rest => do
    let s ← choose (sigs.filter fun s => (name == "?" || s.fn == name) &&
      prev.all (· == s.input))
    let more ← paths sigs (some s.output) rest
    return s.fn :: more

def complete (lib : Library) (goal cert : Option String) (slots : List String) :
    E (Search String Product) := do
  let f := (← UK35.Bridge.verify lib.spec lib.impl (some lib.proof)).source.file
  if goal.isNone && slots.contains "?" then
    throw "unresolved: fix a target or the implementation before inferring laws"
  if slots.isEmpty || slots.length > 12 ||
      f.signatures.length ^ (slots.filter (· == "?")).length > 1024 then
    throw "unresolved: experiment candidate budget"
  -- The provider does not depend on the path. Check it once per fixed goal.
  let fixed ← goal.mapM fun s => prepare s lib.spec lib.impl lib.proof
  let proposals : Search String Product := do
    let path ← paths f.signatures none slots
    let target ← match goal with
      | some s => pure s
      | none => attempt (Symbolic.compose lib.spec lib.impl lib.proof path)
    let task ← match fixed with
      | some t => pure t
      | none => attempt (prepare target lib.spec lib.impl lib.proof)
    let proof ← match cert with
      | some h => pure h
      | none => attempt (YutaGen.Prove.derive task path)
    -- issue calls the independent verifier with this exact library and path.
    let (impl,checked) ← attempt (YutaGen.Prove.issue task path proof)
    return ⟨target,impl,checked,path⟩
  return proposals

def file? (s : String) : IO (Option String) := do
  if s == "-" then return none
  return some (← IO.FS.readFile s)

def run (args : List String) : IO UInt32 := do
  let goal::spec::impl::proof::cert::out::slots := args |
    IO.eprintln "TARGET|- SPEC IMPL PROOF CERT|- NEW_DIR OP..."; return 2
  let lib := Library.mk (← IO.FS.readFile spec) (← IO.FS.readFile impl) (← IO.FS.readFile proof)
  let result := complete lib (← file? goal) (← file? cert) slots
  match result with
  | .error e => IO.eprintln e; return 1
  | .ok trace =>
    let solutions := answers trace
    let x::_ := solutions | IO.eprintln "unresolved: no verified filling"; return 1
    let dir := System.FilePath.mk out
    IO.FS.createDir dir
    IO.FS.writeFile (dir / "Spec.yuta") x.spec
    IO.FS.writeFile (dir / "Impl.yuta") x.impl
    IO.FS.writeFile (dir / "Proof.yuta") x.proof
    let provenance := if goal == "-" then "inferred" else "given"
    IO.println s!"{provenance} tried={trace.leaves.length} accepted={solutions.length} selected={x.path}"
    return 0
end HoleRules
