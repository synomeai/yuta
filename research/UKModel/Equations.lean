import research.UKModel.Certificates

namespace UKModel.Lower
open UK2 UK2.Expr

def eqKey (w : World) (a : Expr) : E String := do
  let some (_,k) := w.equalities.find? (·.1 == a) | throw "missing equality"
  return k

-- Promote a concrete algebraic value only by reconstructing it. No opaque
-- operation or linear input is coerced to a reusable binding.
def retained (a : Expr) (eq : String) (x : Expr) :=
  sigma shared lin a (fam eq [lift 1 x,.var 0])

def promoteFields (w : World) (a : Expr) (eq : String)
    (make : List Expr → Expr) (xs ps types : List Expr) : E Expr := do
  let n := ps.length
  let original := make xs
  let goal := retained a eq original
  let rebuilt := make ((List.range n).reverse.map fun j => .var (2*j+1))
  let mut t := reflAt eq rebuilt
  for (ty,i) in types.zipIdx.reverse do
    let e ← eqKey w ty
    let h := 2*(n-i-1)
    let partialArgs := xs.zipIdx.map fun (u,j) =>
      if j < i then Expr.var (2*(n-j)-1) else lift (2*n) u
    let lhs := make partialArgs
    let ctx := abstractAt (partialArgs[i]?.getD (.univ 0)) (fam eq [lhs,rebuilt])
    t := backward e ty ctx (.var h) t
  let result := pack (lift (2*n) goal) rebuilt t
  return ps.zipIdx.foldr (fun (p,i) b => Expr.split (lift (2*i) p) (lift (2*i+1) goal) b) result

def rebuildData (w : World) : Nat → Expr → E Expr
  | 0,_ => throw "not finite data"
  | fuel+1,a => do
    unless shareShape w.d.data a do throw "no structural sharing evidence"
    let eq ← eqKey w a
    let post := retained a eq (.var 0)
    let body ← match a with
      | .fam k [] => do
        let f ← family w.d k
        let m := lam .many .index a post
        let gs ← obligations w.d [] k .recurse m
        let arms ← (gs.zip f.rows.zipIdx).mapM fun (ob,r,j) => do
          let types := r.fields.map fun field => (field.binding k).ty
          let parts ← (r.fields.zip ob.scope.slots).mapM fun (field,slot) => do
            match field with
            | .child .. => pure slot
            | .stored b => return app (← rebuildData w fuel b.ty) slot
          let p ← promoteFields w a eq (intro k j) ob.scope.originals.reverse parts types
          return ob.scope.abstractBody p
        pure (elim k (Selection.recurse.routes f) m arms (.var 0))
      | .sigma _ _ l r => do
        let parts := [app (← rebuildData w fuel l) (.var 1),app (← rebuildData w fuel r) (.var 0)]
        let p ← promoteFields w a eq (fun xs => pack a (xs[0]?.getD l) (xs[1]?.getD r))
          [.var 1,.var 0] parts [l,r]
        pure (Expr.split (.var 0) post p)
      | _ => throw "not algebraic data"
    let t := lam .once lin a body
    discard <| Request.fill ⟨[],pi .once lin a post⟩ w.d t
    return t


-- Induction in an open equation. Payloads are consumed by inspecting their
-- constructors. Recursive positions supply exactly one equality per descent.
def resolveFields (w : World) (g : Ctx) (goal : Expr) : E Expr := do
  let mut facts : Facts := []
  let mut payloads := []
  for (b,i) in g.zipIdx do
    if b.mode == .index then continue
    let t ← norm 96 (lift (i+1) b.ty)
    if let .fam k [] := t then
      let f ← family w.d k
      payloads := (i,k,f)::payloads
    else facts := (t,Expr.var i)::facts
  let mut p ← match facts with
    | [(a,x)] => useEquality w goal x a
    | _ => do
      if let .ok q := byConversion w goal then
        let mut r := q
        for (ty,x) in facts do
          let .fam eq [_,_] := ty | throw "expected equation"
          let some (a,_) := w.equalities.find? (·.2 == eq) | throw "not an equality"
          r := backward eq a (lift 1 goal) x r
        pure r
      else conclude w facts goal
  for (i,k,f) in payloads do
    if !f.rows.all (·.fields.isEmpty) then
      -- Reconstruct non-enumerated payloads from their declaration. Both
      -- fields of the certificate are accounted for by the final check.
      let a := fam k []
      let copy ← rebuildData w 32 a
      let body := backward (← eqKey w a) a (lift 3 goal) (.var 0) (lift 2 p)
      p := .split (app copy (.var i)) (lift 1 goal) body
      continue
    let m := lam .many .index (fam k []) (abstractAt (.var i) goal)
    let arms := f.rows.zipIdx.map fun (_,j) => replaceAt (.var i) (intro k j []) 0 p
    p := elim k (Selection.inspect.routes f) m arms (.var i)
  return p

def equationFold (w : World) (k : String) (x claim : Expr)
    (finish : Nat → Branch → Expr → E Expr := fun _ ob => resolveFields w ob.ctx) : E Expr := do
  let f ← family w.d k
  let m := lam .many .index (fam k []) (abstractAt x claim)
  let arms ← (f.rows.zipIdx.zip (Selection.recurse.routes f)).mapM fun ((r,j),bits) => do
    let ob ← branchScope k r bits m
    let goal ← norm 96 (ob.goal k j r m)
    let t ← finish j ob goal
    return ob.abstractBody t
  return elim k (Selection.recurse.routes f) m arms x

def inductionEq (w : World) (name : String) : E (Receipt w name) := do
  let .pi _ b a@(.fam k []) claim ← target w name | throw "expected unary goal"
  receipt w name (lam .once b a (← equationFold w k (.var 0) claim))

-- A data equality x=x, proved by structural induction on x rather than an
-- index-only occurrence. Its use in transport preserves the active demand.
def atArgument (w : World) (key : String) (x goal p : Expr) : E Expr := do
  let a := fam key []
  let some (_,eq) := w.equalities.find? (·.1 == a) | throw "missing argument equality"
  let proof ← equationFold w key x (fam eq [x,x])
  return backward eq a (abstractAt x goal) proof p

-- Split a pair, inspect its first component, and use induction on the
-- second. Neither the pair type nor its constructors are fixture names.
def pairEquation (w : World) (name : String) : E (Receipt w name) := do
  let .pi _ mode a@(.sigma _ _ (.fam k []) (.fam l [])) claim ← target w name
    | throw "expected pair law"
  let t ← norm 96 (exposePair a claim)
  let m := lam .many .index (fam k []) (abstractAt (.var 1) t)
  let f ← family w.d k
  let bits := Selection.inspect.routes f
  let bs ← (f.rows.zipIdx.zip bits).mapM fun ((row,j),mask) => do
    let ob ← branchScope k row mask m
    let goal ← norm 96 (ob.goal k j row m)
    let mut p ← equationFold w l (.var ob.ctx.length) goal
    for (b,i) in ob.ctx.zipIdx do
      let .fam id [] := b.ty | throw "expected data field"
      p ← atArgument w id (.var i) goal p
    return ob.abstractBody p
  let term := lam .once mode a (.split (.var 0) claim (elim k bits m bs (.var 1)))
  receipt w name term

end UKModel.Lower
