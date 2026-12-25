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
  let x ← UK35.settlePart d ⟨[],p.expected⟩ p.term
  return ⟨p,x.val,x.property⟩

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

end UK35.Bridge

namespace UK35.Pipeline
open UK2 YutaLang.Rows YutaLang.Laws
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

-- Open equations use the actual expanded executable as their left index.
-- An equality proof is logical. The two executable sides must separately
-- fit the original frame before turning their variables into indices.
structure Evidence (d : Env) (g : Ctx) (a t u : Expr) where
  proofEnv : Env
  declared : equality {d with globals := []} "$law" a = .ok proofEnv
  evidence : Solution proofEnv ⟨g.map (fun b => .index b.ty),.fam "$law" [expanded d t,u]⟩

def prove (d : Env) (g : Ctx) (a t u : Expr) : UK2.E (Evidence d g a t u) := do
  match he : equality {d with globals := []} "$law" a with
  | .error msg => throw msg
  | .ok e =>
    let claim := Expr.fam "$law" [expanded d t,u]
    let ctx := g.map (fun b => Binder.index b.ty)
    let proof ← UK35.solvePart e ⟨ctx,claim⟩ (reflAt "$law" u)
    return ⟨e,he,proof⟩

structure Equation (d : Env) (g : Ctx) (a t u : Expr) extends Evidence d g a t u where
  source : Request.check ⟨g,a⟩ d t = .ok ()
  target : Request.check ⟨g,a⟩ d u = .ok ()
  reduces : norm 512 (expanded d t) = .ok u

def compareLaw (d : Env) (g : Ctx) (a t u : Expr) :
    UK2.E (Option (Equation d g a t u)) := do
  let x ← UK35.settlePart d ⟨g,a⟩ t
  let y ← UK35.settlePart d ⟨g,a⟩ u
  match r : norm 512 (expanded d t) with
  | .error err => throw err
  | .ok v =>
    if eq : (v == u) = true then
      return some ⟨← prove d g a t u, x.val.solo.mpr x.property, y.val.solo.mpr y.property,
        (Expr.eqb_iff v u).mp eq ▸ r⟩
    return none

private def validate (d : Env) (p : YutaLang.Rows.Project) (names : List String) :
    Nat → Goal → UK2.E (Bool × Nat)
  | 0,_ => throw "unresolved: kernel case budget"
  | fuel+1,goal => do
    let op ← lookup p.library goal.fn
    let vs ← variables names op.dom goal.input
    unless vs.map Prod.fst == goal.vars do throw "variable ordering"
    let g : Ctx := vs.map fun x => ⟨lin,UK2.Bridge.ty x.2⟩
    let a := UK2.Bridge.ty op.cod
    let t := UK2.Expr.app (.global goal.fn) (← encode vs 64 op.dom goal.input)
    let u ← encode vs 64 op.cod goal.output
    if (← compareLaw d g a t u).isSome then return (true,fuel)
    let some (x,k) := vs.find? fun (_,k) => !k.root.ctors.isEmpty &&
        k.root.decl.shape.rows.all List.isEmpty | return (false,fuel)
    let mut left := fuel
    for tag in k.root.ctors do
      let (ok,n) ← validate d p names (min fuel left) (YutaLang.Derivation.specialize goal x tag)
      unless ok do return (false,n)
      left := n
    return (true,left)
termination_by n _ => n
decreasing_by exact Nat.lt_succ_of_le (Nat.min_le_left _ _)

def mismatches (d : Env) (project : YutaLang.Rows.Project) (spec : Contract) :
    UK2.E (List String) := do
  let names := project.families.flatMap Family.names ++ spec.sigs.map (·.fn)
  let mut failed := []
  for goal in ← goals spec do
    unless (← validate d project names 65536 goal).1 do failed := goal.law :: failed
  return failed.reverse

end UK35.Pipeline

namespace UK35.Bridge
open UK2
-- With laws, only a successful replay can reach assembly.
inductive Outcome where
  | verified (project : Project)
  | pending (spec impl : String) (goals : List YutaLang.Laws.Requirement)

def checkSourceWith (spec impl : String) (proof : Option String)
    (verified : YutaLang.Rows.File → Project → E α)
    (pending : String → String → List YutaLang.Laws.Requirement → E α) : E α := do
  match ← YutaLang.Laws.verifyAlong spec impl proof deriveView with
  | .verified f p views =>
    let project ← assemble f p (merge (views.flatMap Prod.snd))
    let failed ← UK35.Pipeline.mismatches project.env p (← YutaLang.Laws.readSpec spec)
    unless failed.isEmpty do throw s!"unresolved: kernel equations {failed}"
    verified f project
  | .openGoals s i gs => pending s i gs

def checkSource (spec impl : String) (proof : Option String) : E Outcome :=
  checkSourceWith spec impl proof (fun _ p => pure (.verified p))
    (fun s i gs => pure (.pending s i gs))

def verify (spec impl : String) (proof : Option String) : E Project := do
  let .verified p ← checkSource spec impl proof | throw "unresolved laws"
  return p

#print axioms Call.valid
end UK35.Bridge
