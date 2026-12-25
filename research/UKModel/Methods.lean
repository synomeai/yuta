import research.UKModel.Certificates

namespace UKModel.Lower
open UK2 UK2.Expr

def indexedMotive (key : String) (f : Family) (ix : List Expr) (body : Expr) :
    E (List Nat × Expr) := do
  let indices ← ix.mapM fun x => do
    let .var i := x | throw "expected variable indices"
    return i
  unless indices.eraseDups == indices do throw "repeated index"
  let mBody := mapVars (fun d j =>
    if j == 0 then .var d
    else if indices.contains (j-1) then .var (d+ix.length-indices.idxOf (j-1))
    else .var (d+j+ix.length)) 0 body
  let indexed := f.indices.foldr (fun a t => lam .many .index a t)
    (lam .many .index (fam key ((List.range ix.length).reverse.map Expr.var)) mBody)
  return (indices,indexed)

-- Reduce a universally quantified claim to the kernel's actual constructor
-- obligations. A parameter consumed at the root becomes an index on descent.
-- No method is installed as an axiom or global.
def reduceClaim (w : World) (name : String) : E Conditional := do
  let claim ← target w name
  let (g,body) := openPi claim
  let ⟨_,.fam key ix⟩::params := g | throw "expected final family argument"
  let f ← family w.d key
  let (_,indexed) ← indexedMotive key f ix body
  let goals ← obligations w.d params key .recurse indexed
  let mut methods : Ctx := []
  let mut requirements := []
  let mut arms := []
  for (ob,i) in goals.zipIdx do
    let outer := if ob.scope.recursive.isEmpty then params else params.map (fun b => Binder.index b.ty)
    let t := quantify outer ob.expected
    let .pi _ b a u := t | throw "expected a method with parameters"
    let method := pi .many b a u
    methods := ⟨shared,method⟩::methods
    requirements := requirements ++ [method]
    let k := ob.scope.ctx.length
    let fields := (List.range k).reverse.map Expr.var
    let arm := ob.scope.abstractBody (apps (.var (k+params.length+goals.length-1-i))
      (((List.range params.length).reverse.map (fun j => Expr.var (k+j))) ++ fields))
    let shifted := lift 1 arm
    arms := arms ++ [shifted]
  let proof := closeLam methods (closeLam g
    (elim key (Selection.recurse.routes f) (lift 1 indexed) arms (.var 0)))
  let ty := quantify methods claim
  discard <| Request.fill ⟨[],ty⟩ w.d proof
  discard <| replay w.d ty proof 512
  return ⟨requirements,⟨ty,proof⟩⟩

-- Replacing an indexed computation by its retained result requires both
-- an actual witness and an equation to the logical computation. Derive a
-- step whose types mention the old history, but whose term uses only the
-- retained witness. The caller must still provide it at each descent.
def retainedStep (w : World) (g : Ctx) (goal ih state : Expr)
    (rule : Part) (args : List Expr) : E Conditional := do
  let a ← computeAt 96 (← infer w.d 512 false g state).ty
  let some (_,eq) := w.equalities.find? (·.1 == a) | throw "missing equality for retained result"
  let prev ← computeAt 96 state
  let atResult := fun t => replaceAt (lift 1 prev) (.var 0) 0 (lift 1 t)
  let premise := fam eq [lift 1 prev,.var 0]
  let ih' := atResult ih
  let values := args.map fun x => if x == state then Expr.var 2 else lift 3 x
  let head ← specialize rule.expected values
  let facts := [(← computeAt 96 head,apps rule.term values),(lift 2 ih',Expr.var 0)]
  let p ← conclude w facts (lift 2 (atResult goal))
  let t := backward eq a (abstractAt (lift 3 prev) (lift 3 goal)) (.var 1) p
  let ctx := [Binder.mk lin (lift 1 ih'),⟨lin,premise⟩,⟨lin,a⟩] ++ g
  let ty := quantify ctx (lift 3 goal)
  let term := closeLam ctx t
  discard <| Request.fill ⟨[],ty⟩ w.d term
  discard <| replay w.d ty term 512
  return ⟨[a,premise,ih'],⟨ty,term⟩⟩

end UKModel.Lower
