import YutaLang.Laws
import research.UK35.BridgeLayout
import research.UK35.Batch

namespace UK35.Bridge
open UK2 UK3
open YutaLang.Rows (Key Construction File)
open UK2.Bridge (ty signature translate)

structure Call (d : Env) where
  part : Part
  checked : Checked d [] part
  budget : InBudget (resources d []) checked.demand

def certify (d : Env) (p : Part) : E (Call d) := do
  let x ← UK35.inspect d [] p
  if h : ∀ i : Fin (resources d []).length,
      YutaCore.Fits ((resources d []).get i).mode (x.demand i.val) then
    return ⟨p,x,h⟩
  throw "binder usage"

theorem Call.valid {d} (x : Call d) :
    Request.check ⟨[],x.part.expected⟩ d x.part.term = .ok () :=
  x.checked.solo.mpr x.budget

-- Keep the implementation itself and an exact lookup witness in the
-- final environment, including the operation's mode and the full body.
structure Definition (d : Env) where
  name : String
  input : Key
  output : Key
  term : Expr
  checked : Checked d [] ⟨signature input output,term⟩
  installed : d.globals.find? (·.name == name) =
    some ⟨name,⟨.pass .reuse, signature input output⟩,.definition term⟩

local instance : DecidableEq Expr := fun x y => decidable_of_iff (x == y) (Expr.eqb_iff x y)
deriving instance DecidableEq for Source, Entry

private def witness (d : Env) (c : Construction) : E (Definition d) := do
  let some entry := d.globals.find? (·.name == c.name) | throw "missing operation"
  let .definition t := entry.source | throw "missing body"
  let a := c.stage.dom
  let b := c.stage.cod
  if h : d.globals.find? (·.name == c.name) =
      some ⟨c.name,⟨.pass .reuse,signature a b⟩,.definition t⟩ then
    return ⟨c.name,a,b,t,← UK35.inspect d [] ⟨signature a b,t⟩,h⟩
  throw "operation mode or type mismatch"

structure Project where
  spec : String
  impl : String
  product : YutaLang.Rows.Project
  env : Env
  keys : List Key
  layouts : (i : Fin keys.length) → Layout env keys (keys.get i)
  exports : List (Definition env)

-- Do not expose private helpers through arbitrary executable arguments.
def inputTree : Nat → Expr → Bool
  | n+1,.intro _ _ xs => xs.all (inputTree n)
  | _,_ => false

def Project.apply (p : Project) (name : String) (arg : Expr) : E (Call p.env) := do
  let some op := p.exports.find? (·.name == name) | throw "unknown export"
  unless inputTree 512 arg do throw "expected a closed constructor tree"
  certify p.env ⟨ty op.output,.app (.global op.name) arg⟩

-- Traverse only bindings selected by the actual product resolver. Internal
-- helpers are kept before their callers but are not exported. Source names
-- are unique in a single Rows project. Deduplicate shared subgraphs.
private def merge (cs : List Construction) :=
  cs.eraseDupsBy (fun c x => c.name == x.name)

private def deriveView (c : Construction) (deps : List (String × List Construction)) :
    E (List Construction) := do
  unless deps.map Prod.fst == c.dependencies do throw "dependency order"
  return merge (deps.flatMap Prod.snd) ++ [c]

private def assemble (f : File) (p : YutaLang.Rows.Project)
    (cs : List Construction) : E Project := do
  let (t,_) ← translate cs
  let ops ← cs.mapM (witness t.env)
  let exports ← p.library.mapM fun (name,s) => do
    let some op := ops.find? (·.name == name) | throw "missing export"
    unless op.input == s.dom && op.output == s.cod do throw "export key mismatch"
    return op
  let layouts ← YutaRun.Direct.Elim.collect (n := t.keys.length)
    (B := fun i => Layout t.env t.keys (t.keys.get i))
    (fun i => verifyLayout t.env t.keys (t.keys.get i))
  return ⟨f.spec,f.impl,p,t.env,t.keys,layouts,exports⟩

-- Preserve the exact dependency order used to build the executable.
-- Model replay must not run a second resolver or include unselected helpers.
def compileWithTrace (f : File) : E (Project × List Construction) := do
  let (p,views) ← YutaLang.Rows.interpretProject 256 f deriveView
  let cs := merge (views.flatMap Prod.snd)
  return (← assemble f p cs,cs)

-- This entry point is for source-only checking without a law contract.
def compile (f : File) : E Project := do
  return (← compileWithTrace f).1

-- With laws, only a successful replay can reach assembly.
inductive Outcome where
  | verified (project : Project)
  | pending (spec impl : String) (goals : List YutaLang.Laws.Requirement)

def checkSource (spec impl : String) (proof : Option String) : E Outcome := do
  match ← YutaLang.Laws.verifyAlong spec impl proof deriveView with
  | .verified f p views => return .verified (← assemble f p (merge (views.flatMap Prod.snd)))
  | .openGoals s i gs => return .pending s i gs

def verify (spec impl : String) (proof : Option String) : E Project := do
  let .verified p ← checkSource spec impl proof | throw "unresolved laws"
  return p

#print axioms Call.valid
end UK35.Bridge

namespace UK35.Pipeline
open YutaLang.Rows
-- Read product syntax at the resolved field types. Only variables introduced
-- by the left pattern are allowed on the right, at the identical Key.
def encode (vs : List (String × Key)) : Nat → Key → Node → UK2.E UK2.Expr
  | 0,_,_ => throw "constructor depth"
  | n+1,k,.call name xs => do
    if let some i := vs.findIdx? (·.1 == name) then
      unless vs[i]? == some (name,k) && xs.isEmpty do throw "variable key"
      return .var i
    let i := k.root.ctors.idxOf name
    if h : i < k.root.decl.shape.rows.length then
      let fields ← k.fields ⟨i,h⟩
      unless fields.length == xs.length do throw "constructor arity"
      return .intro k.label i (← (fields.zip xs).mapM fun (a,x) => encode vs n a x)
    throw s!"unknown constructor {name}"

end UK35.Pipeline
