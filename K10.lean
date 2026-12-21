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
  | .arrow a b => do return .pi .once .linear (← lowerTy s a) (wk (← lowerTy s b))

private def lowerValue (s : Scope) (Γ : Ctx s.length) (expected : Term s.length) :
    Expr → Except String (Term s.length)
  | .var x => resolve s x false
  | .call f arg => do
    let t ← resolve s f false
    let some (.pi _ _ A _) := infer Γ t | throw s!"'{f}' is not a function"
    return .app t (← lowerValue s Γ A arg)
  | .pair a b => do
    let .sigma _ _ A B := expected | throw "pair requires a pair result type"
    let l ← lowerValue s Γ A a
    return .pack expected l (← lowerValue s Γ (inst B l) b)

private def fresh (s : Scope) (x : String) : Except String Unit := do
  if s.any (fun e => e.1 == x) then throw s!"duplicate name '{x}'"

private def lowerBody (s : Scope) (Γ : Ctx s.length) (goal : Term s.length) :
    Body → Except String (Term s.length)
  | .ret v => lowerValue s Γ goal v
  | .split p x y b => do
    fresh s x
    fresh ((x,false)::s) y
    let r ← resolve s p false
    let some (.sigma u v A B) := infer Γ r | throw "K7: ill-typed split"
    let t ← lowerBody ((y,false)::(x,false)::s) (.bind (.bind Γ u A) v B) (wk (wk goal)) b
    return .split r (wk goal) t

-- Build a closed expected signature and a separate closed implementation.
-- Value parameter names in Impl may differ from their names in Spec.
private def lower (out : Ty) (body : Body) (s : Scope) (Γ : Ctx s.length) (xs : List String) :
    List Param → Except String (Term s.length × Term s.length)
  | [] => do
    if !xs.isEmpty then throw "too many Impl parameters"
    let ty ← lowerTy s out
    return (ty,← lowerBody s Γ ty body)
  | ⟨a,none⟩::ps => do
    fresh s a
    let (B,t) ← lower out body ((a,true)::s) (.bind Γ .ghostReuse (.univ 0)) xs ps
    return (.pi .once .ghostReuse (.univ 0) B,.lam .once .ghostReuse (.univ 0) t)
  | ⟨_,some ty⟩::ps => do
    let x::rest := xs | throw "too few Impl parameters"
    fresh s x
    let A ← lowerTy s ty
    let (B,t) ← lower out body ((x,false)::s) (.bind Γ .linear A) rest ps
    return (.pi .once .linear A B,.lam .once .linear A t)

-- One checked closed term for either a function or a pure proof.
private def lowerClosed (d : Source) (xs : List String) (body : Body) :=
  lower d.result body [] .nil xs d.params

-- Leibniz transport over closed functions. The predicate is an erased
-- parameter. Only the supplied evidence for the predicate is consumed.
def equality (A x y : Term 0) : Term 0 :=
  let pred := Term.pi .many .linear A (.univ 0)
  let atX := Term.app (.var 0) (wk x)
  let atY := Term.app (.var 0) (wk y)
  .pi .many .ghostReuse pred (.pi .once .linear atX (wk atY))

def reflexivity (A x : Term 0) : Term 0 :=
  .lam .many .ghostReuse (.pi .many .linear A (.univ 0))
    (.lam .once .linear (.app (.var 0) (wk x)) (.var 0))

-- Check the proof itself before conversion. A common reduct is sufficient;
-- failure at this budget says nothing about impossibility.
def proofCheck (A x y : Term 0) : Bool :=
  match check 0 .nil (reflexivity A x) with
  | none => false
  | some (T,_) => decide (reduce 64 T = reduce 64 (equality A x y))

theorem proofAtTarget {A x y : Term 0} (h : proofCheck A x y = true) :
    Conv.AtType .nil (reflexivity A x) (equality A x y) := by
  unfold proofCheck at h
  cases e : check 0 .nil (reflexivity A x) with
  | none => rw [e] at h; contradiction
  | some z =>
    obtain ⟨T,p⟩ := z
    rw [e] at h
    have same : reduce 64 T = reduce 64 (equality A x y) := of_decide_eq_true h
    exact ⟨T,(Conv.checked e).2.1,_,Conv.reduces 64 T,by rw [same]; exact Conv.reduces 64 _⟩

private def lawOK (d : Source) (A t : Term 0) : Except String Unit := do
  let some law := d.law | return ()
  let (B,rhs) ← lowerClosed d law.args law.rhs
  unless B == A do throw "law signature mismatch"
  let some (R,_) := checkWith exactView .nil rhs | throw "invalid reference function in law"
  unless R == A do throw "law result type mismatch"
  unless proofCheck A t rhs do
    throw s!"Proof: refl did not establish '{law.name}' within conversion budget"

structure Checked where
  decl : Source
  plan : Plan 0
  valid : ∃ t A, lowerClosed decl decl.args decl.body = .ok (A,t) ∧
    checkWith exactView .nil t = some (A,plan) ∧ lawOK decl A t = .ok ()

def Checked.label (p : Checked) :=
  let role := if p.decl.proofOnly then "Proof" else "Impl"
  let law := match p.decl.law,p.decl.proofName with
    | some l,some name => s!" + Proof.{name}.{l.name}"
    | _,_ => ""
  s!"{role}.{p.decl.impl}.{p.decl.op} : Spec.{p.decl.spec}{law}"

def verify (src : String) : Except String Checked := do
  let d ← source.run src
  unless (d.params.map (·.name)).Nodup do throw "duplicate Spec parameter"
  match lowered : lowerClosed d d.args d.body with
  | .error msg => throw msg
  | .ok (expected,t) =>
    match h : checkWith exactView .nil t with
    | none =>
      if (infer .nil t).isNone then throw "K7: ill-typed body or split"
      throw "K7: linear use or capture violation"
    | some (A,p) =>
      if same : A = expected then
        match ok : lawOK d A t with
        | .error msg => throw msg
        | .ok _ => return ⟨d,p,⟨t,A,by rw [same]; exact lowered,h,ok⟩⟩
      else throw "K7: result type disagrees with Spec"

structure Program where
  entry : Checked
  code : Code
  checked : entry.decl.proofOnly = false ∧ emit (layout .nil) entry.plan = some code

def Program.inputs (p : Program) := p.entry.decl.params.filterMap (·.ty)

def build (src : String) : Except String Program := do
  let d ← verify src
  if h : d.decl.proofOnly = false then
    match e : emit (layout .nil) d.plan with
    | none => throw "K7: no executable projection"
    | some code => return ⟨d,code,h,e⟩
  else throw "Proof has no runtime entry"

private def decode : Ty → Tree Nat → Except String Value
  | .arrow ..,_ => .error "CLI cannot supply a function argument"
  | .leaf _,.leaf n => .ok (.atom n)
  | .pair a b,.pair x y => do return .pair (some (← decode a x)) (some (← decode b y))
  | _,_ => .error "argument shape disagrees with Spec"

private def render : Value → Except String String
  | .atom n => .ok (toString n)
  | .pair (some a) (some b) => do return s!"({← render a}, {← render b})"
  | _ => .error "unexpected runtime result"

-- No recursion or named global calls in this fragment. Count the emitted tree.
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
