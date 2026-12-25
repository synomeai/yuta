import research.UKModel.Certificates

namespace UKModel.Lower
open UK2 UK2.Expr

-- Induction in an open equation. Payloads are consumed by inspecting their
-- constructors. Recursive positions supply exactly one equality per descent.
def resolveFields (w : World) (g : Ctx) (goal : Expr) : E Expr := do
  let mut facts : Facts := []
  let mut enums := []
  for (b,i) in g.zipIdx do
    if b.mode == .index then continue
    let t ← norm 96 (lift (i+1) b.ty)
    if let .fam k [] := t then
      let f ← family w.d k
      unless f.rows.all (·.fields.isEmpty) do throw "expected enumeration"
      enums := (i,k,f)::enums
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
  for (i,k,f) in enums do
    let m := lam .many .index (fam k []) (abstractAt (.var i) goal)
    let arms := f.rows.zipIdx.map fun (_,j) => replaceAt (.var i) (intro k j []) 0 p
    p := elim k (Selection.inspect.routes f) m arms (.var i)
  return p

def equationFold (w : World) (k : String) (x claim : Expr) : E Expr := do
  let f ← family w.d k
  let m := lam .many .index (fam k []) (abstractAt x claim)
  let arms ← (f.rows.zipIdx.zip (Selection.recurse.routes f)).mapM fun ((r,j),bits) => do
    let ob ← branchScope k r bits m
    let goal ← norm 96 (ob.goal k j r m)
    let t ← resolveFields w ob.ctx goal
    return ob.abstractBody t
  return elim k (Selection.recurse.routes f) m arms x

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
