import K10.Parser
import K7

namespace Yuta.K10
open K7 Mixed

-- Newest first. Type names and value names occupy the same K7 scope.
abbrev Scope := List (String × Bool)
private def resolve (s : Scope) (x : String) (typeName : Bool) : Except String (Term s.length) := do
  let i := s.findIdx (fun e => e.1 == x)
  if h : i < s.length then
    if s[i].2 != typeName then throw s!"wrong kind of name '{x}'"
    return .var ⟨i,h⟩
  throw s!"unknown name '{x}'"

private def lowerTy (s : Scope) : Ty → Except String (Term s.length)
  | .leaf x => resolve s x true
  | .pair a b => do return .sigma .linear .linear (← lowerTy s a) (wk (← lowerTy s b))

private def lowerValue (s : Scope) (expected : Term s.length) :
    Tree String → Except String (Term s.length)
  | .leaf x => resolve s x false
  | .pair a b => do
    let .sigma _ _ A B := expected | throw "pair requires a pair result type"
    let l ← lowerValue s A a
    return .pack expected l (← lowerValue s (inst B l) b)

private def fresh (s : Scope) (x : String) : Except String Unit := do
  if s.any (fun e => e.1 == x) then throw s!"duplicate name '{x}'"

private def lowerBody (s : Scope) (goal : Term s.length) :
    Body → Except String (Term s.length)
  | .ret v => lowerValue s goal v
  | .split p x y b => do
    fresh s x
    fresh ((x,false)::s) y
    let r ← resolve s p false
    let t ← lowerBody ((y,false)::(x,false)::s) (wk (wk goal)) b
    return .split r (wk goal) t

-- Build a closed expected signature and a separate closed implementation.
-- Value parameter names in Impl may differ from their names in Spec.
private def lower (out : Ty) (body : Body) (s : Scope) (xs : List String) :
    List Param → Except String (Term s.length × Term s.length)
  | [] => do
    if !xs.isEmpty then throw "too many Impl parameters"
    let ty ← lowerTy s out
    return (ty,← lowerBody s ty body)
  | ⟨a,none⟩::ps => do
    fresh s a
    let (B,t) ← lower out body ((a,true)::s) xs ps
    return (.pi .once .ghostReuse (.univ 0) B,.lam .once .ghostReuse (.univ 0) t)
  | ⟨_,some ty⟩::ps => do
    let x::rest := xs | throw "too few Impl parameters"
    fresh s x
    let A ← lowerTy s ty
    let (B,t) ← lower out body ((x,false)::s) rest ps
    return (.pi .once .linear A B,.lam .once .linear A t)

structure Program where
  decl : Source
  code : Code
  checked : ∃ (t A : Term 0) (p : Plan 0),
    lower decl.result decl.body [] decl.args decl.params = .ok (A,t) ∧
    checkWith exactView .nil t = some (A,p) ∧ emit (layout .nil) p = some code

def Program.label (p : Program) :=
  s!"Impl.{p.decl.impl}.{p.decl.op} : Spec.{p.decl.spec}"
def Program.inputs (p : Program) := p.decl.params.filterMap (·.ty)

def build (src : String) : Except String Program := do
  let d ← source.run src
  unless (d.params.map (·.name)).Nodup do throw "duplicate Spec parameter"
  match lowered : lower d.result d.body [] d.args d.params with
  | .error msg => throw msg
  | .ok (expected,t) =>
    match h : checkWith exactView .nil t with
    | none =>
      if (infer .nil t).isNone then throw "K7: ill-typed body or split"
      throw "K7: linear use or capture violation"
    | some (A,p) =>
      if same : A = expected then
        match e : emit (layout .nil) p with
        | none => throw "K7: no executable projection"
        | some code =>
          return ⟨d,code,⟨t,A,p,by rw [same]; exact lowered,h,e⟩⟩
      else throw "K7: result type disagrees with Spec"

private def decode : Ty → Tree Nat → Except String Value
  | .leaf _,.leaf n => .ok (.atom n)
  | .pair a b,.pair x y => do return .pair (some (← decode a x)) (some (← decode b y))
  | _,_ => .error "argument shape disagrees with Spec"

private def render : Value → Except String String
  | .atom n => .ok (toString n)
  | .pair (some a) (some b) => do return s!"({← render a}, {← render b})"
  | _ => .error "unexpected runtime result"

-- No recursion or source-level calls in this fragment. Count the emitted tree.
private def depth : Code → Nat
  | .var _ => 1
  | .lam c => 1 + depth c
  | .app f x | .split f x => 1 + max (depth f) (depth x)
  | .pack x y => 1 + max (match x with | none => 0 | some a => depth a)
      (match y with | none => 0 | some a => depth a)

def execute (p : Program) (args : List String) : Except String String := do
  if args.length != p.inputs.length then throw s!"expected {p.inputs.length} arguments"
  let mut env := []
  let mut code := p.code
  for ty in p.inputs, arg in args do
    let value ← decode ty (← argument.run arg)
    code := .app code (.var env.length)
    env := value :: env
  let some result := K7.run (depth code + 1) env.reverse code
    | throw "K7: execution failed"
  render result

def evaluate (src : String) (args : List String) := build src >>= fun p => execute p args
end Yuta.K10
