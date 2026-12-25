import research.UKModel.Equations
import research.UKModel.Instances
import research.UKModel.Methods

namespace UKModel.Lower
open UK2 UK2.Expr

-- Equality traces are untrusted generators of ordinary eliminators.
structure Equation where
  a : Expr
  key : String
  x : Expr
  y : Expr
  proof : Expr
  deriving Inhabited

def Equation.ty (p : Equation) := fam p.key [p.x,p.y]
def Equation.up (p : Equation) (i : Nat) : Equation :=
  {p with x := lift i p.x, y := lift i p.y, proof := lift i p.proof}

def asEquation (w : World) (ty proof : Expr) : E Equation := do
  let .fam k [x,y] ← computeAt 96 ty | throw "expected equation"
  let some (a,_) := w.equalities.find? (·.2 == k) | throw "not equality"
  return ⟨a,k,x,y,proof⟩

def Equation.reverse (p : Equation) : Equation :=
  let goal := fam p.key [lift 1 p.y,.var 0]
  ⟨p.a,p.key,p.y,p.x,backward p.key p.a goal p.proof (reflAt p.key p.y)⟩

def Equation.map (p : Equation) (w : World) (a : Expr) (f : Expr → Expr) : E Equation := do
  let k ← eqKey w a
  let placeholder := Expr.global "$hole"
  let ctx := fam k [abstractAt placeholder (f placeholder),lift 1 (f p.y)]
  let t := backward p.key p.a ctx p.proof (reflAt k (f p.y))
  asEquation w (fam k [f p.x,f p.y]) t

def rewriteGoal (p : Equation) (goal : Expr) :=
  computeAt 96 (replaceAt p.x p.y 0 goal)

def rewriteProof (ps : List Equation) (goal : Expr) (finish : Expr → E Expr) : E Expr := do
  let a ← computeAt 96 goal
  match ps with
  | [] => finish a
  | p::rest =>
    let b ← rewriteGoal p a
    if a == b then return ← rewriteProof rest a finish
    let t ← rewriteProof rest b finish
    return backward p.key p.a (abstractAt p.x a) p.proof t

def Equation.change (p byEq : Equation) : E Equation := do
  let goal ← rewriteGoal byEq p.ty
  let .fam _ [x,y] := goal | throw "expected an equality"
  if p.ty == goal then return p
  return {p with x,y,proof := backward byEq.key byEq.a (abstractAt byEq.x p.ty) byEq.reverse.proof p.proof}


def symbol (w : World) (name : String) : E Expr := do
  let some f := w.terms.lookup name | throw s!"missing {name}"
  return f


-- Prove a telescope of continuations using the same verified equation.
partial def continuations (w : World) (ty eq proof : Expr) : E Expr := do
  match ty with
  | .sigma _ _ a b =>
    let p ← continuations w a eq proof
    return pack ty p (← continuations w (subst [p] b) eq proof)
  | .pi k mode a b =>
    return lam k mode a (← continuations w b (lift 1 eq) (lift 1 proof))
  | _ => useEquality w (← computeAt 96 ty) proof (← computeAt 96 eq)

-- Distribute a structural equality proof through products and functions.
partial def solveFields (w : World) (k : String) (x ty : Expr) : E Expr := do
  match ty with
  | .sigma _ _ a b =>
    let p ← solveFields w k x a
    return pack ty p (← solveFields w k x (subst [p] b))
  | .pi c b a t => return lam c b a (← solveFields w k (lift 1 x) t)
  | _ =>
    if let .ok t := byConversion w ty then return t
    equationFold w k x ty

-- Extract a component of a right-associated tree of reusable facts.
def selectFact : Nat → Expr → Expr → E (Expr × Expr)
  | 0,.sigma _ _ t _,v => pure (t,.split v (lift 1 t) (.var 1))
  | n+1,.sigma _ _ _ r,v => do
    let tail := subst [.univ 0] r
    selectFact n tail (.split v (lift 1 tail) (.var 0))
  | 0,t,v => pure (t,v)
  | _,_,_ => throw "missing continuation"

end UKModel.Lower
