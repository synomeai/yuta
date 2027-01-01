import Yuta.Kernel_BatchDischarge
import Yuta.Kernel_IncrementalProject
import Yuta.Kernel_EnvironmentNormalization
import Yuta.Kernel_ResourceReduction

/-! Checked functions offered to others. A front end builds the environment;
nothing here depends on the language it read. -/
namespace Yuta.ProjectChecking
open Yuta.Term Yuta.Metatheory

def signature (m : YutaUsage.Grant) (a b : Expr) := Expr.pi .many m a (lift 1 b)

-- Keep the implementation itself and an exact lookup witness in the
-- final environment, including the operation's own mode, that of its argument and the full body.
structure Definition (d : Env) where
  name : String
  mode : YutaUsage.Grant
  input : Expr
  output : Expr
  term : Expr
  checked : Checked d [] ⟨signature mode input output,term⟩
  installed : d.globals.find? (·.name == name) =
    some ⟨name,⟨.reuse,signature mode input output⟩,.definition term⟩

structure Project where
  spec : String
  impl : String
  env : Env
  exports : List (Definition env)

local instance : DecidableEq Expr := fun x y => decidable_of_iff (x == y) (Expr.eqb_iff x y)
deriving instance DecidableEq for Source, Entry

/-- The function `name`, when it takes closed data to closed data. -/
def Definition.of (d : Env) (name : String) : E (Definition d) := do
  let some entry := d.globals.find? (·.name == name) | throw "missing operation"
  let .definition t := entry.source | throw "missing body"
  let .pi .many m a b := entry.binding.ty | throw "expected a function to call many times"
  if h : d.globals.find? (·.name == name) =
      some ⟨name,⟨.reuse,signature m a b⟩,.definition t⟩ then
    return ⟨name,m,a,b,t,← inspect d [] ⟨signature m a b,t⟩,h⟩
  throw "operation mode or type mismatch"

def Project.of (spec impl : String) (d : Env) (names : List String) : E Project := do
  d.audit
  return ⟨spec,impl,d,← names.mapM (Definition.of d)⟩

-- Do not expose private helpers through arbitrary executable arguments.
def inputTree : Nat → Expr → Bool
  | n+1,.intro _ _ xs => xs.all (inputTree n)
  | _,_ => false

structure Call (d : Env) where
  part : Part
  checked : Checked d [] part
  budget : InBudget (resources d []) checked.demand

def certify (d : Env) (p : Part) : E (Call d) := do
  let x ← settlePart d ⟨[],p.expected⟩ p.term
  return ⟨p,x.val,x.property⟩

theorem Call.valid {d} (x : Call d) :
    Request.check ⟨[],x.part.expected⟩ d x.part.term = .ok () :=
  x.checked.solo.mpr x.budget

def Project.apply (p : Project) (name : String) (arg : Expr) : E (Call p.env) := do
  let some op := p.exports.find? (·.name == name) | throw "unknown export"
  unless inputTree 512 arg do throw "expected a closed constructor tree"
  certify p.env ⟨op.output,.app (.global op.name) arg⟩

#print axioms Call.valid
end Yuta.ProjectChecking
