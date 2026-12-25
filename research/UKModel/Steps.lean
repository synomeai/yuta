import research.UKModel.Algebra
namespace UKModel.Lower
open UK2 UK2.Expr YutaLang.Model
open YutaLang.Rows (Node)

structure Tactic where
  alg : Algebra
  ctx : Ctx
  vars : Table
  facts : List (String × Expr × Expr)
  rules : List (String × Part)
  goal : Expr

namespace Tactic
def w (t : Tactic) := t.alg.w
def value (t : Tactic) (n : Node) := lower t.w ⟨t.ctx,t.vars,[]⟩ n
def fact (t : Tactic) (n : Node) : E (Expr × Expr) := do
  let x ← identOf n
  let some v := t.facts.lookup x | throw s!"unknown hypothesis {x}"
  return v
def extend (t : Tactic) (g : Ctx) : Tactic :=
  let up := lift g.length
  {t with ctx := g ++ t.ctx, vars := t.vars.map fun (x,v) => (x,up v)
          facts := t.facts.map fun (x,a,p) => (x,up a,up p)
          goal := up t.goal}

partial def equation (t : Tactic) (n : Node) : E Equation := do
  let a := t.alg
  let v := t.value
  let go := t.equation
  match n with
  | .call "rev" [x] => return (← go x).reverse
  | .call "change" (x::xs) =>
    let mut p ← go x
    for y in xs do p ← p.change (← go y)
    return p
  | .call "addZero" [x] => a.addZero (← v x)
  | .call "addSucc" [x,y] => a.addSucc (← v x) (← v y)
  | .call "cancel" [x] => a.cancelSucc (← go x)
  | .call "appendNil" [x] => a.appendNil (← v x)
  | .call "assoc" [x,y,z] => a.assoc (← v x) (← v y) (← v z)
  | .call "lenCat" [x,y] => a.lenCat (← v x) (← v y)
  | .call "snoc" [x,y] => a.lenSnoc (← v x) (← v y)
  | .call "cancelLt" [x,y,z] => a.cancelLt (← v x) (← v y) (← v z)
  | .call "lessSelf" [x] => a.lessSelf (← v x)
  | .call "lessExtra" [x,y] => a.lessExtra (← v x) (← v y)
  | .call "lessOffset" [x,y,z] => a.lessOffset (← v x) (← v y) (← v z)
  | .call "leftZero" [x,y,p] => return (← a.zeroParts (← v x) (← v y) (← go p)).1
  | .call "rightZero" [x,y,p] => return (← a.zeroParts (← v x) (← v y) (← go p)).2
  | .call "applyTrue" (x::xs) =>
    let (ty,p) ← t.fact x
    let .pi _ _ pre post ← norm 96 ty | throw "implication"
    let arg ← rewriteProof (← xs.mapM go) pre (fun _ => pure (intro "$holds" 0 []))
    asEquation t.w (subst [arg] post) (app p arg)
  | .call "emptyBySize" [x,p] =>
    let xs ← v x
    let eq ← go p
    let k ← eqKey t.w Algebra.seq
    let cond := fun z u => elim a.n [[],[false]] (lam .many .index a.num Algebra.seq)
      [Algebra.empty,lam .once lin a.num (lift 1 u)] z
    let test := fun z => cond z xs
    let q ← eq.map t.w Algebra.seq test
    let aux := fam k [xs,test (a.len xs)]
    let m := lam .many .index Algebra.seq
      (fam k [.var 0,cond (a.len (.var 0)) (.var 0)])
    let f ← family t.w.d "$list"
    let bs ← (f.rows.zipIdx.zip (Selection.inspect.routes f)).mapM fun ((row,j),bits) => do
      let ob ← branchScope "$list" row bits m
      let post ← norm 96 (ob.goal "$list" j row m)
      let mut body ← byConversion t.w post
      for (b,i) in ob.ctx.zipIdx do
        let .fam key [] := b.ty | throw "expected data"
        body ← atArgument t.w key (.var i) post body
      return ob.abstractBody body
    let r ← asEquation t.w aux (elim "$list" (Selection.inspect.routes f) m bs xs)
    let goal := fam k [xs,Algebra.empty]
    asEquation t.w goal (← rewriteProof [r,q] goal (byConversion t.w))
  | _ =>
    let (ty,p) ← t.fact n
    asEquation t.w ty p

def finish (t : Tactic) (cmd : Node) : E Expr := do
  match cmd with
  | .call "exact" [x] => return (← t.fact x).2
  | .call "rw" xs =>
    let ps ← xs.mapM t.equation
    rewriteProof ps t.goal (fun goal => construct t.w 64 goal)
  | .call "under" [b] =>
    let .pi c mode a body := t.goal | throw "expected implication"
    return lam c mode a (← finish {t.extend [⟨mode,a⟩] with goal := body} b)
  | _ => throw "expected a proof"

def proveFields (t : Tactic) : List Node → E Expr
  | [] => throw "missing field proof"
  | [x] => t.finish x
  | x::xs => do
    let .sigma _ _ a b := t.goal | throw "too many field proofs"
    let p ← context (toString (repr x)) (finish {t with goal := a} x)
    return pack t.goal p (← proveFields {t with goal := subst [p] b} xs)

def introduce (t : Tactic) (cmds : List Node) : E Expr := do
  let .fam k ix ← norm 96 t.goal | throw "expected predicate"
  let (j,args,post) ← introduction t.w k ix
  let p ← proveFields {t with goal := ← norm 96 post} cmds
  return intro k j (args ++ [p])

-- Generalize hypotheses containing the scrutinized value. No premise
-- can change its type by an unchecked textual substitution.
def splitNat (t : Tactic) (id : String) (zero : Node) (arg : String) (succ : Node)
    (run : Tactic → Node → E Expr) : E Expr := do
  let a := t.alg
  let x ← t.value (.call id [])
  let n := t.facts.length
  let fs := t.facts.zipIdx.map fun ((_,ty,_),i) => Binder.mk shared (lift i ty)
  let all := quantify fs.reverse (lift n t.goal)
  let m := lam .many .index a.num (abstractAt x all)
  let eqN ← eqKey t.w a.num
  let branches ← [false,true].mapM fun pos => do
    let extra : Ctx := if pos then [⟨lin,fam eqN [.var 1,.var 0]⟩,
      ⟨shared,a.num⟩,⟨lin,a.num⟩] else []
    let z := if pos then a.succ (.var 1) else a.zero
    let change := fun v => replaceAt (lift extra.length x) z 0 (lift extra.length v)
    let (g,post) := openPi (change all)
    let vs := t.vars.map fun (nm,v) => (nm,lift n (change v))
    let facts := t.facts.zipIdx.map fun ((name,ty,_),i) =>
      (name,lift n (change ty),Expr.var (n-i-1))
    let vars := if pos then (arg,.var (n+1))::vs else vs
    let p ← run {t with ctx := g ++ extra ++ t.ctx,vars,facts,goal := post} (if pos then succ else zero)
    let result := closeLam g p
    if !pos then return result
    let actual := replaceAt (lift 1 x) (a.succ (.var 0)) 0 (lift 1 all)
    let contextTy := abstractAt (.var 2) (lift 2 actual)
    let b := backward (← eqKey t.w a.num) a.num contextTy (.var 0) result
    return lam .once lin a.num (.split (app (← rebuildData t.w 32 a.num) (.var 0)) (lift 1 actual) b)
  return apps (elim a.n [[],[false]] m branches x) (t.facts.map fun (_,_,v) => v)

def inspectResult (t : Tactic) (rule : String) (arg : Node) (name : String)
    (cases : List Node) (run : Tactic → Node → E Expr) : E Expr := do
  let some part := t.rules.lookup rule | throw "unknown inspection rule"
  let x ← t.value arg
  let .fam key [_,result] ← specialize part.expected [x] | throw "expected result relation"
  let result ← norm 96 result
  let f ← family t.w.d key
  let [a,b] := f.indices | throw "expected two indices"
  let e ← eqKey t.w a
  let holder := lam .many .index a (lam .many .index b (lam .many .index (fam key [.var 1,.var 0])
    (pi .once shared (fam e [.var 2,lift 3 x])
      (replaceAt (lift 4 result) (.var 2) 0 (lift 4 t.goal)))))
  let gs ← obligations t.w.d t.ctx key .inspect holder
  unless gs.length == cases.length do throw "result coverage"
  let arms ← ((gs.zip f.rows.zipIdx).zip cases).mapM fun ((ob,row,j),cmd) => do
    let .call "branch" [.call "args" ns,body] := cmd | throw "result branch"
    let width := ob.scope.ctx.length
    unless ns.length+2 == width do throw "result arity"
    let .pi _ _ pre post ← norm 96 (ob.scope.goal key j row holder) | throw "result predicate"
    let t' := t.extend (⟨shared,pre⟩::ob.scope.ctx)
    let bnd::_ := ob.scope.ctx | throw "result equation"
    let p ← asEquation t.w (lift 2 bnd.ty) (.var 1)
    let q ← asEquation t.w (lift 1 pre) (.var 0)
    let hf ← p.change q
    let xs := (← ns.mapM identOf).zip ((List.range ns.length).reverse.map fun i => Expr.var (i+2))
    let r ← run {t' with vars := xs ++ t'.vars, goal := post, facts := (name,hf.ty,hf.proof)::t'.facts} body
    return ob.scope.abstractBody (lam .once shared pre r)
  return app (elim key (Selection.inspect.routes f) holder arms (app part.term x)) (reflAt e x)

partial def run (t : Tactic) (cmd : Node) : E Expr := do
  match cmd with
  | .call "cases" [.call n [],body] => t.splitNat n body "$pred" body run
  | .call "cases" [.call n [],z,.call "next" [.call arg [],s]] =>
    t.splitNat n z arg s run
  | .call "inspect" [.call p [],x,.call n [],.call "branches" bs] =>
    t.inspectResult p x n bs run
  | .call "haveEq" [.call n [],x,b] =>
    let p ← context n (t.equation x)
    run {t with facts := (n,p.ty,p.proof)::t.facts} b
  | .call "build" fields => t.introduce fields
  | _ => throw "unknown evidence instruction"

end Tactic

def preservation (w : World) (name : String) (args script : Node)
    (rules : List (String × Part)) : E (Receipt w name) := do
  let .call "args" params := args | throw "method arguments"
  let .call "preserve" [.call "args" ns,.call "facts" fs,cmd] := script | throw "method script"
  let (g,goal) := openPi (← target w name)
  let ⟨_,.fam k ix⟩::rest := g | throw "expected evidence argument"
  let f ← family w.d k
  let (indices,m) ← indexedMotive k f ix goal
  let [ob] ← obligations w.d rest k .inspect m | throw "expected one relation row"
  let [row] := f.rows | throw "expected one row"
  let width := ob.scope.ctx.length
  unless ns.length+1 == width do throw "wrong relation bindings"
  let (b::_) := ob.scope.ctx | throw "evidence"
  let vars := (← ns.mapM identOf).zip ((List.range ns.length).reverse.map fun j => Expr.var (j+1))
  let more := (params.dropLast.reverse.zipIdx).filterMap fun (.call x _,j) =>
    if indices.contains j then none else some (x,Expr.var (width+j))
  let facts ← fs.zipIdx.mapM fun (x,j) => do
    let (ty,v) ← selectFact j (lift 1 b.ty) (.var 0)
    return (← identOf x,ty,v)
  let post ← norm 96 (ob.scope.goal k 0 row m)
  let t : Tactic := ⟨← algebra w,ob.scope.ctx ++ rest,vars ++ more,facts,rules,post⟩
  let p ← t.run cmd
  let arm := ob.scope.abstractBody p
  let mut body := elim k (Selection.inspect.routes f) (lift 1 m) [lift 1 arm] (.var 0)
  for (b,j) in rest.zipIdx do
    if indices.contains j then continue
    let .fam el [] := b.ty | throw "expected enumeration"
    let data ← family w.d el
    unless data.rows.all (·.fields.isEmpty) do throw "unsupported extra parameter"
    let bs := data.rows.zipIdx.map fun (_,l) => replaceAt (.var (j+1)) (intro el l []) 0 body
    let mot := lam .many .index b.ty (abstractAt (.var (j+1)) goal)
    body := elim el (Selection.inspect.routes data) mot bs (.var (j+1))
  receipt w name (closeLam g body)
end UKModel.Lower
