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

-- Parse the P1 data declaration using the production Node grammar. This
-- experiment supports one closed enumeration and direct recursion.
-- No claims about the remaining model commands follow from this projection.
open YutaLang YutaLang.Rows Std.Internal.Parsec Std.Internal.Parsec.String in
def history (spec : String) : UK2.E Unit := do
  let cmds ← UKModel.commands spec
  let [.call _ (.call id [] :: ctors)] := cmds.filter (fun | .call n _ => n == "data")
    | throw "expected a single data declaration"
  let fields := ctors.flatMap (fun | .call _ xs => xs)
  let [arg] := (fields.filter (· != .call id [])).eraseDups
    | throw "expected a single payload type"
  let [.call _ (.call payload [] :: values)] := cmds.filter
      (fun | .call n xs => n == "shape" && xs.head? == some arg)
    | throw "expected a closed enum"
  unless !values.isEmpty && values.all (fun | .call _ args => args.isEmpty) do throw "unsupported payload"
  let d ← declareData {} payload ⟨[],values.map fun _ => ⟨[],[]⟩⟩
  let rows ← ctors.mapM fun ctor => do
    let .call _ fields := ctor
    let fs ← fields.mapM fun x => do
      if x == .call id [] then return Field.child lin []
      if x == .call payload [] then return Field.stored ⟨shared,.fam payload []⟩
      throw "unsupported field"
    return Row.mk fs []
  let d ← declare d id ⟨[],rows⟩
  discard <| induction d id

end UKModel
