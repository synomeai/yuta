import research.UKModel.Simulation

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
  let .fam k [x,y] ← norm 96 ty | throw "expected equation"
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
  norm 96 (replaceAt p.x p.y 0 goal)

def rewriteProof (ps : List Equation) (goal : Expr) (finish : Expr → E Expr) : E Expr := do
  let a ← norm 96 goal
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

structure Algebra where
  w : World
  n : String
  plus : Expr
  cmp : Expr
  append : Expr
  size : Expr
  one : Expr

def algebra (w : World) : E Algebra := do
  let .fam n [] ← w.typeName "number" | throw "expected natural numbers"
  return ⟨w,n,← symbol w "plus",← symbol w "less",← symbol w "cat",← symbol w "size",← symbol w "singleton"⟩

namespace Algebra
def num (a : Algebra) := fam a.n []
def zero (a : Algebra) := intro a.n 0 []
def succ (a : Algebra) (x : Expr) := intro a.n 1 [x]
def add (a : Algebra) (x y : Expr) := apps a.plus [x,y]
def lt (a : Algebra) (x y : Expr) := apps a.cmp [x,y]
def cat (a : Algebra) (x y : Expr) := apps a.append [x,y]
def len (a : Algebra) (x : Expr) := app a.size x
def seq := fam "$list" []
def empty := intro "$list" 0 []
def bool := fam "$bit" []
def flag (b : Bool) := intro "$bit" (if b then 1 else 0) []

-- Abstract a fresh variable before instantiating the induction. In
-- particular, induction on a numeral must not abstract other literals.
def foldEq (a : Algebra) (out : Expr) (key : String) (x : Expr)
    (lhs rhs : Expr → Expr) : E Equation := do
  let eq ← eqKey a.w out
  let u := Expr.global "$ind"
  let goal := fam eq [lhs u,rhs u]
  let t ← equationFold a.w key u goal
  asEquation a.w (replaceAt u x 0 goal) (replaceAt u x 0 t)

def addZero (a : Algebra) (y : Expr) :=
  a.foldEq a.num a.n y (a.add a.zero) id
def addSucc (a : Algebra) (x y : Expr) :=
  a.foldEq a.num a.n y (a.add (a.succ x)) (fun t => a.succ (a.add x t))
def appendNil (a : Algebra) (x : Expr) := a.foldEq seq "$list" x (a.cat · empty) id
def assoc (a : Algebra) (x y z : Expr) :=
  a.foldEq seq "$list" x (fun t => a.cat (a.cat t y) z) (fun t => a.cat t (a.cat y z))
def lenCat (a : Algebra) (x y : Expr) :=
  a.foldEq a.num "$list" x (fun t => a.len (a.cat t y)) (fun t => a.add (a.len y) (a.len t))
def lenSnoc (a : Algebra) (x y : Expr) :=
  a.foldEq a.num "$list" x (fun t => a.len (a.cat t (app a.one y))) (fun t => a.succ (a.len t))
def cancelLt (a : Algebra) (x y z : Expr) :=
  a.foldEq bool a.n z (fun t => a.lt (a.add x t) (a.add y t)) (fun _ => a.lt x y)

-- Injectivity of successor follows by congruence with predecessor.
def cancelSucc (a : Algebra) (p : Equation) : E Equation := do
  let pred := lam .once lin a.num (elim a.n [[],[false]] (lam .many .index a.num a.num)
    [a.zero,lam .once lin a.num (.var 0)] (.var 0))
  p.map a.w a.num (app pred)


-- Compare a length against a sum. The extra successor may occur on
-- either side of the summand that is cancelled.
def lessLength (a : Algebra) (xs : Expr) (bound : Expr → Expr) (b : Bool)
    (moveSucc : Expr → E (List Equation)) : E Equation := do
  let eq ← eqKey a.w bool
  let goal := fun z => fam eq [a.lt (a.len z) (bound (a.len z)),flag b]
  let u := Expr.global "$ind"
  let m := lam .many .index seq (abstractAt u (goal u))
  let f ← family a.w.d "$list"
  let bs ← (f.rows.zipIdx.zip (Selection.recurse.routes f)).mapM fun ((row,j),bits) => do
    let ob ← branchScope "$list" row bits m
    let post ← norm 96 (ob.goal "$list" j row m)
    if j == 0 then return ← byConversion a.w post
    let ps ← moveSucc (a.len (.var 1))
    let p ← rewriteProof ps post (fun t => resolveFields a.w ob.ctx t)
    return ob.abstractBody p
  let t := elim "$list" (Selection.recurse.routes f) m bs xs
  asEquation a.w (goal xs) t

def lessSelf (a : Algebra) (xs : Expr) := a.lessLength xs id false (fun _ => pure [])

def lessExtra (a : Algebra) (xs k : Expr) :=
  a.lessLength xs (fun n => a.add n (a.succ k)) true
    (fun n => do return [← a.addSucc n (lift 3 k)])

def lessOffset (a : Algebra) (xs b e : Expr) : E Equation := do
  -- S b + (len xs + e) = S (b + (len xs + e)). Commute the first
  -- successor once per descent using induction on e and on the list.
  let eq ← eqKey a.w bool
  let goal := fun z => fam eq [a.lt (a.len z) (a.succ (a.add b (a.add (a.len z) e))),flag true]
  let u := Expr.global "$ind"
  let m := lam .many .index seq (abstractAt u (goal u))
  let f ← family a.w.d "$list"
  let bs ← (f.rows.zipIdx.zip (Selection.recurse.routes f)).mapM fun ((row,j),bits) => do
    let ob ← branchScope "$list" row bits m
    let post ← norm 96 (ob.goal "$list" j row m)
    if j == 0 then return ← byConversion a.w post
    let p ← rewriteProof [← a.addSucc (a.len (.var 1)) (lift 3 e)] post
      (fun t => resolveFields a.w ob.ctx t)
    return ob.abstractBody p
  asEquation a.w (goal xs) (elim "$list" (Selection.recurse.routes f) m bs xs)

-- An equation to zero forces both summands to vanish, using induction
-- into equations. In the successor case the equality selects any required
-- endpoint by a two-branch observation.
def zeroParts (a : Algebra) (x y : Expr) (p : Equation) : E (Equation × Equation) := do
  let eq ← eqKey a.w a.num
  let prop := fun z => fam eq [a.add x z,a.zero]
  let left := fun z => fam eq [z,a.zero]
  let u := Expr.global "$ind"
  let m := lam .many .index a.num (abstractAt u (pi .once lin (prop u) (lift 1 (left u))))
  let base := lam .once lin (prop a.zero)
    (backward eq a.num (left a.zero) (.var 0) (reflAt eq a.zero))
  let succ := a.succ (.var 0)
  let premise := fam eq [a.succ (a.add (lift 1 x) (.var 0)),a.zero]
  let observe := fun z => elim a.n [[],[false]] (lam .many .index a.num a.num)
    [a.zero,lam .once lin a.num (lift 1 succ)] z
  let q ← asEquation a.w (lift 1 premise) (.var 0)
  let t ← q.map a.w a.num (fun z => lift 1 (observe (.global "$hole")) |> replaceAt (.global "$hole") z 0)
  let act ← atArgument a.w a.n (.var 1) (left (lift 1 succ)) t.proof
  let step := lam .once lin a.num (lam .once lin premise act)
  let proof := app (elim a.n [[],[false]] m [base,step] y) p.proof
  let py ← asEquation a.w (left y) proof
  return (← p.change py,py)

end Algebra
end UKModel.Lower
