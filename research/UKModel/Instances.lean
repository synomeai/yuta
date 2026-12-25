import research.UKModel.Certificates

namespace UKModel.Lower
open UK2 UK2.Expr

-- Recover an introduction telescope by unifying the result indices.
-- Never synthesize a value for an unconstrained field.
partial def matchIndex (pat value : Expr) (acc : List (Nat × Expr)) : E (List (Nat × Expr)) := do
  match pat,value with
  | .var j,t =>
    if let some v := acc.lookup j then same v t
    return (j,t)::acc
  | .intro k i ps,.intro l j xs =>
    unless k == l && i == j && ps.length == xs.length do throw "constructor mismatch"
    (ps.zip xs).foldlM (fun r (p,x) => matchIndex p x r) acc
  | _,_ => same pat value; return acc

def introduction (w : World) (k : String) (ix : List Expr) : E (Nat × List Expr × Expr) := do
  let f ← family w.d k
  for (row,j) in f.rows.zipIdx do
    if row.result.length != ix.length then continue
    let .ok sub := (row.result.zip ix).foldlM (fun r (p,x) => matchIndex p x r) [] | continue
    let some (.stored b) := row.fields.getLast? | throw "missing evidence"
    let xs ← (List.range (row.fields.length-1)).mapM fun i => do
      let some t := sub.lookup (i+1) | throw "unconstrained argument"
      return t
    return (j,xs.reverse,subst xs b.ty)
  throw "no matching evidence constructor"

-- Holds has just one constructor at true. To derive a conditional equation,
-- guard its lhs by the index. The true branch reduces by reflexivity.
def vacuousEq (w : World) (goal : Expr) : E Expr := do
  let .fam key [x,y] := goal | throw "expected equation"
  let some (a,_) := w.equalities.find? (·.2 == key) | throw "unknown equality"
  let bitTy := fam "$bit" []
  let guarded := elim "$bit" [[],[]] (lam .many .index bitTy a) [lift 2 x,lift 2 y] (.var 1)
  let m := lam .many .index bitTy (lam .many .index (fam "$holds" [.var 0])
    (fam key [guarded,lift 2 y]))
  return elim "$holds" [[]] m [reflAt key y] (.var 0)

-- Try equations under conjunctions, independent of their nesting depth.
def witnessIn : Expr → Option Expr
  | .sigma _ _ l _ => witnessIn l
  | .fam _ [lhs,rhs] => do
    let .ok values := matchIndex rhs lhs [] | none
    values.lookup 0
  | _ => none

def construct (w : World) : Nat → Expr → E Expr
  | 0,_ => throw "evidence depth"
  | fuel+1,goal => do
    let a ← norm 512 goal
    match a with
    | .sigma _ _ l r =>
      let p ← match witnessIn r with
        | some v => pure v
        | none => construct w fuel l
      return pack a p (← construct w fuel (subst [p] r))
    | .pi c b t@(.fam "$holds" [.intro "$bit" 0 []]) body =>
      return lam c b t (← vacuousEq w body)
    | .pi c b t body => return lam c b t (← construct w fuel body)
    | .fam k ix =>
      if w.predicates.any (·.2 == k) then
        let (j,args,p) ← introduction w k ix
        return intro k j (args ++ [← construct w fuel p])
      byConversion w a
    | _ => throw "unresolved evidence"

-- Check both the precondition and the postcondition at each point.
-- No implication is accepted on the strength of a false premise.
def instanceAt (w : World) (name : String) (args : List Expr) : E Unit := do
  let mut a ← target w name
  for v in args do
    let .pi _ _ ty body := a | throw "argument count"
    same (← infer w.d 512 false [] v).ty ty
    a := subst [v] body
  if let .pi _ _ pre body := a then
    let p ← construct w 64 pre
    discard <| Request.fill ⟨[],pre⟩ w.d p
    a := subst [p] body
  let t ← construct w 64 a
  discard <| Request.fill ⟨[],a⟩ w.d t
  discard <| replay w.d a t 512


-- When the induction hypothesis is itself indexed by a computed result,
-- eliminate that evidence to expose the result constructor. Generalize
-- larger indices first so a subterm cannot hide the original scrutinee.
def refineEvidence (w : World) (ctx : Ctx) (hyp : Expr) (goal : Expr) : E Expr := do
  let .fam k ix ← norm 96 (← infer w.d 512 false ctx hyp).ty | throw "expected indexed evidence"
  let f ← family w.d k
  let mut body := lift (ix.length+1) goal
  for (x,j) in ix.zipIdx.reverse do
    body := replaceAt (lift (ix.length+1) x) (.var (ix.length-j)) 0 body
  let subject := fam k ((List.range ix.length).reverse.map Expr.var)
  let m := f.indices.foldr (lam .many .index) (lam .many .index subject body)
  let goals ← obligations w.d ctx k .inspect m
  let arms ← (goals.zip f.rows.zipIdx).mapM fun (ob,row,j) => do
    let .fam p xs ← norm 96 (ob.scope.goal k j row m) | throw "expected postcondition"
    let (tag,values,post) ← introduction w p xs
    let b::_ := ob.scope.ctx | throw "expected an equation"
    let facts := [(← norm 96 (lift 1 b.ty),Expr.var 0)]
    let eq ← conclude w facts (← norm 96 post)
    return ob.scope.abstractBody (intro p tag (values ++ [eq]))
  return elim k (Selection.inspect.routes f) m arms hyp

def indexedInduction (w : World) (name : String) : E (Receipt w name) := do
  let .pi _ mode a@(.fam k []) body ← target w name | throw "expected unary data"
  let f ← family w.d k
  let m := lam .many .index a body
  let goals ← obligations w.d [] k .recurse m
  let arms ← (goals.zip f.rows.zipIdx).mapM fun (ob,row,j) => do
    let goal ← norm 96 (ob.scope.goal k j row m)
    if ob.scope.ctx.isEmpty then return ← construct w 64 goal
    let ⟨_,.fam el []⟩::tail := ob.scope.ctx | throw "expected payload"
    let enum ← family w.d el
    unless enum.rows.all (·.fields.isEmpty) do throw "expected enumeration"
    let motive := lam .many .index (fam el []) goal
    let bs ← enum.rows.zipIdx.mapM fun (_,l) =>
      refineEvidence w tail (.var 0) (subst [intro el l []] goal)
    let t := elim el (Selection.inspect.routes enum) (lift 1 motive) (bs.map (lift 1)) (.var 0)
    return ob.scope.abstractBody t
  receipt w name (lam .once mode a (elim k (Selection.recurse.routes f) m arms (.var 0)))

end UKModel.Lower
