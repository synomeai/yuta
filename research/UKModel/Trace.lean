import research.UKModel.Operations

namespace UKModel
open UK2 UK2.Expr

-- Generate the eliminator as an ordinary higher-order proof. One initial
-- witness is consumed exactly once along a history. Step methods are reusable.
def induction (d : Env) (key : String) : E Part := do
  let f ← family d key
  let a := fam key []
  let m := motiveTy key f
  let goals ← obligations d [.index m] key .recurse (.var 0)
  let mut g := [Binder.index m]
  for (goal,i) in goals.zipIdx do
    let b : Binder := match lift i goal.expected with
      | .pi _ mode x y => ⟨shared,pi .many mode x y⟩
      | t => ⟨lin,t⟩
    g := b::g
  g := ⟨lin,a⟩::g
  let n := goals.length
  let bodies := goals.zipIdx.map fun (goal,i) =>
    let k := goal.scope.ctx.length
    apps (.var (n-i+k)) ((List.range k).reverse.map Expr.var)
  let motive := Expr.var (n+1)
  reject "missing method" "coverage" (derive d g key .recurse motive (.var 0) bodies.tail)
  let body ← derive d g key .recurse motive (.var 0) bodies
  let ty := g.foldl (fun t b => pi .once b.mode b.ty t) (app motive (.var 0))
  let cert := g.foldl (fun t b => lam .once b.mode b.ty t) body
  discard <| Request.fill ⟨[],ty⟩ d cert
  discard <| replay d ty cert 512
  return ⟨ty,cert⟩

end UKModel
