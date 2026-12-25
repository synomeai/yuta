import research.UKModel.Methods

namespace UKModel.Lower
open UK2 UK2.Expr

-- Structural evidence for a value, indexed by that exact value. Constructing
-- it consumes the input once. Only previously audited finite data layouts
-- participate, never functions, capabilities supplied as externals or axioms.
def viewName (k : String) := "$view." ++ k

structure Views where
  env : Env
  builders : Table := []

def addView (v : Views) (k : String) : E Views := do
  let f ← family v.env k
  unless f.indices.isEmpty do throw "expected first-order layout"
  let vk := viewName k
  let a := fam k []
  let rows ← f.rows.zipIdx.mapM fun (r,j) => do
    let mut fields := []
    for field in r.fields do
      let ⟨mode,t@(.fam key [])⟩ := field.binding k | throw "unsupported view field"
      unless mode == lin do throw "expected linear storage"
      let evidence := match field with
        | .child .. => Field.child lin [.var 0]
        | .stored _ => Field.stored ⟨lin,.fam (viewName key) [.var 0]⟩
      fields := fields ++ [.stored (.index t),evidence]
    let args := (List.range r.fields.length).reverse.map (fun i => Expr.var (2*i+1))
    return Row.mk fields [intro k j args]
  let d ← declareData v.env vk ⟨[a],rows⟩
  let motive := lam .many .index a (fam vk [.var 0])
  let goals ← obligations d [] k .recurse motive
  let arms ← (goals.zip f.rows.zipIdx).mapM fun (ob,row,j) => do
    let mut args := []
    for ((x,slot),field) in (ob.scope.originals.reverse.zip ob.scope.slots).zip row.fields do
      let evidence ← match field with
        | .child .. => pure slot
        | .stored b => do
          let .fam key [] := b.ty | throw "expected stored data"
          let some builder := v.builders.lookup key | throw "missing earlier view"
          pure (app builder slot)
      args := args ++ [x,evidence]
    return ob.scope.abstractBody (intro vk j args)
  let t := lam .once lin a (elim k (Selection.recurse.routes f) motive arms (.var 0))
  let goal := pi .once lin a (fam vk [.var 0])
  discard <| Request.fill ⟨[],goal⟩ d t
  discard <| replay d goal t 512
  return ⟨d,(k,t)::v.builders⟩

-- A case certificate for every constructor including its recursive positions.
-- The same indexed term can be inspected while its original value remains
-- inaccessible to active computation.
def inspectView (v : Views) (k : String) : E Unit := do
  let a := fam k []
  let vk := viewName k
  let f ← family v.env vk
  let tag := "$tag." ++ k
  let d ← declareData v.env tag ⟨[],f.rows.map fun _ => ⟨[],[]⟩⟩
  let out := fam tag []
  let visit := fun id (m : Expr) => do
    let famDef ← family d id
    let gs ← obligations d [] id .inspect m
    let arms := gs.zipIdx.map fun (ob,j) => ob.scope.abstractBody (intro tag j [])
    return elim id (Selection.inspect.routes famDef) m arms (.var 0)
  let direct ← visit k (lam .many .index a out)
  -- The direct projection is logical only: it is used below in an index.
  let eq := "$tagEq." ++ k
  let d ← equality d eq out
  let va := fam vk [.var 0]
  let m := lam .many .index a (lam .many .index va
    (sigma lin lin out (sigma lin lin (fam eq [.var 0,lift 2 direct]) (fam vk [.var 3]))))
  let goals ← obligations d [] vk .inspect m
  let arms ← (goals.zip f.rows.zipIdx).mapM fun (ob,row,j) => do
    let t := intro tag j []
    let result := ob.scope.goal vk j row m
    let .sigma _ _ _ tail ← computeAt 96 result | throw "expected a result pair"
    let keep := intro vk j ob.scope.originals.reverse
    return ob.scope.abstractBody (pack result t (pack (subst [t] tail) (reflAt eq t) keep))
  let term := lam .once .index a (lam .once lin va
    (elim vk (Selection.inspect.routes f) m arms (.var 0)))
  let ty := pi .once .index a (pi .once lin va (apps m [.var 1,.var 0]))
  discard <| Request.fill ⟨[],ty⟩ d term
  discard <| replay d ty term 512
  return ()


-- Unpack each reconstructed field exactly once and use equality elimination
-- to prove the rebuilt constructor is the original index.
def rebuildRow (w : World) (key eq : String) (j : Nat) (original : Expr) (args : List Expr)
    (pairs : List Expr) (types : List Expr) : E Expr := do
  let n := pairs.length
  let lhs := intro key j ((List.range n).reverse.map fun i => .var (2*i+1))
  let goal := sigma lin lin (fam key []) (fam eq [.var 0,lift 1 original])
  let facts ← (types.zipIdx.zip args).mapM fun ((ty,i),x) => do
    let some (_,e) := w.equalities.find? (·.1 == ty) | throw "missing field equality"
    let k := 2*(n-1-i)
    return (fam e [.var (k+1),lift (2*n) x],Expr.var k)
  let proof ← conclude w facts (fam eq [lhs,lift (2*n) original])
  let term := pack (lift (2*n) goal) lhs proof
  return pairs.zipIdx.foldr (fun (p,i) t => Expr.split (lift (2*i) p) (lift (2*i+1) goal) t) term

-- A decoder is itself an ordinary proof of Σ y : A, y = x. This checks
-- preservation of every field and recursive child, not just the outer tag.
def restore (w : World) (decoders : Table) (k : String) : E Expr := do
  let a := fam k []
  let some (_,eq) := w.equalities.find? (·.1 == a) | throw "missing equality"
  let vk := viewName k
  let va := fam vk [.var 0]
  let f ← family w.d vk
  let src ← family w.d k
  let m := lam .many .index a (lam .many .index va
    (sigma lin lin a (fam eq [.var 0,.var 2])))
  let goals ← obligations w.d [] vk .recurse m
  let arms ← (goals.zip src.rows.zipIdx).mapM fun (ob,row,j) => do
    let mut args := []
    let mut pairs := []
    let mut types := []
    for (field,i) in row.fields.zipIdx do
      let some x := ob.scope.slots[2*i]? | throw "missing original"
      let some p := ob.scope.slots[2*i+1]? | throw "missing child"
      let t := (field.binding k).ty
      let .fam key [] := t | throw "expected data"
      let value ← match field with
        | .child .. => pure p
        | .stored _ => do
          let some decoder := decoders.lookup key | throw "earlier decoder"
          pure (apps decoder [x,p])
      args := args ++ [x]
      types := types ++ [t]
      pairs := pairs ++ [value]
    let body ← rebuildRow w k eq j (intro k j args) args pairs types
    return ob.scope.abstractBody body
  let term := lam .once .index a (lam .once lin va
    (elim vk (Selection.recurse.routes f) m arms (.var 0)))
  let ty := pi .once .index a (pi .once lin va (apps m [.var 1,.var 0]))
  discard <| Request.fill ⟨[],ty⟩ w.d term
  discard <| replay w.d ty term 512
  return term

def roundtrip (w : World) (i : YutaLang.Model.Input) : E Unit := do
  let v ← i.project.env.families.reverse.foldlM (fun v f => addView v f.1) (Views.mk w.d [])
  let w := {w with d := v.env}
  let mut decoders := []
  for (k,builder) in v.builders.reverse do
    inspectView v k
    let a := fam k []
    let forbidden := lam .once .index a (app builder (.var 0))
    reject "using an index as an active observation" "binder usage"
      (infer v.env 512 true [] forbidden)
    let decoder ← context k (restore w decoders k)
    decoders := (k,decoder)::decoders
    let some (_,eq) := w.equalities.find? (·.1 == a) | throw "missing equality"
    let goal := pi .once lin a (sigma lin lin a (fam eq [.var 0,.var 1]))
    let term := lam .once lin a (apps decoder [.var 0,app builder (.var 0)])
    discard <| Request.fill ⟨[],goal⟩ v.env term
    discard <| replay v.env goal term 512

end UKModel.Lower
