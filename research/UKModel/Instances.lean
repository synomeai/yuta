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
    let a ← computeAt 512 goal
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
-- Consume any number of independent hypotheses. The telescope supplies
-- their positions, so no assumption is made about child/parameter order.
def refineAll (w : World) (ctx : Ctx) (goal : Expr) (facts : Facts) :
    List Nat → E Expr
  | [] => do
    let .fam k ix ← computeAt 96 goal | throw "expected indexed goal"
    let (j,vs,post) ← introduction w k ix
    let result ← conclude w facts (← computeAt 96 post)
    return intro k j (vs ++ [result])
  | i::rest => do
    let hyp := Expr.var i
    let .fam k ix ← computeAt 96 (← infer w.d 512 false ctx hyp).ty | throw "expected evidence"
    let f ← family w.d k
    let mut body := lift (ix.length+1) goal
    for (x,j) in ix.zipIdx.reverse do
      body := replaceAt (lift (ix.length+1) x) (.var (ix.length-j)) 0 body
    body := replaceAt (lift (ix.length+1) hyp) (.var 0) 0 body
    let subject := fam k ((List.range ix.length).reverse.map Expr.var)
    let m := f.indices.foldr (lam .many .index) (lam .many .index subject body)
    let goals ← obligations w.d ctx k .inspect m
    let arms ← (goals.zip f.rows.zipIdx).mapM fun (ob,row,j) => do
      let post ← computeAt 96 (ob.scope.goal k j row m)
      let n := ob.scope.ctx.length
      let mut next := facts.map fun (a,t) => (lift n a,lift n t)
      if let b::_ := ob.scope.ctx then
        next := (← computeAt 96 (lift 1 b.ty),.var 0)::next
      let p ← refineAll w (ob.scope.ctx ++ ctx) post next (rest.map (·+n))
      return ob.scope.abstractBody p
    return elim k (Selection.inspect.routes f) m arms hyp
termination_by xs => xs.length
decreasing_by simp

def indexedInduction (w : World) (name : String) : E (Receipt w name) := do
  let .pi _ mode a@(.fam k []) body ← target w name | throw "expected unary data"
  let f ← family w.d k
  let m := lam .many .index a body
  let goals ← obligations w.d [] k .recurse m
  let arms ← (goals.zip f.rows.zipIdx).mapM fun (ob,row,j) => do
    let goal ← computeAt 96 (ob.scope.goal k j row m)
    let ids := ob.scope.ctx.zipIdx.filterMap fun (b,i) => if b.mode == .index then none else some i
    return ob.scope.abstractBody (← refineAll w ob.scope.ctx goal [] ids)
  receipt w name (lam .once mode a (elim k (Selection.recurse.routes f) m arms (.var 0)))

end UKModel.Lower
