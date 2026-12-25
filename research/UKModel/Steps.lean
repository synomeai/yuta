import research.UKModel.Algebra
namespace UKModel.Lower
open UK2 UK2.Expr YutaLang.Model
open YutaLang.Rows (Node)

def applyLemma (w : World) (s : Scope) (rules : List (String × Part)) (n : Node) : E Part := do
  let .call key args := n
  let some rule := rules.lookup key | throw s!"unproved premise {key}"
  let xs ← args.mapM fun x => lower w s x
  return ⟨← specialize rule.expected xs,apps rule.term xs⟩

structure Tactic where
  w : World
  ctx : Ctx
  vars : Table
  facts : List (String × Expr × Expr)
  rules : List (String × Part)
  goal : Expr

namespace Tactic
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
  let v := t.value
  let go := t.equation
  match n with
  | .call "rev" [x] => return (← go x).reverse
  | .call "change" (x::xs) =>
    let mut p ← go x
    for y in xs do p ← p.change (← go y)
    return p
  | .call "cong" [.call z [],expr,h] =>
    let p ← go h
    let f := fun x => lower t.w ⟨t.ctx,(z,x)::t.vars,[]⟩ expr
    let a ← typeAt t.w ⟨t.ctx,t.vars,[]⟩ (← f p.x)
    let template ← f (.global "$hole")
    p.map t.w a (fun x => replaceAt (.global "$hole") x 0 template)
  | .call "applyEq" (.call key []::xs) =>
    let some rule := t.rules.lookup key | throw "unknown lemma"
    let vs ← xs.mapM fun arg => do
      if let .call "byEq" [h] := arg then return (← go h).proof
      v arg
    asEquation t.w (← specialize rule.expected vs) (apps rule.term vs)
  | .call "applyTrue" (x::xs) =>
    let (ty,p) ← t.fact x
    let .pi _ _ pre post ← computeAt 96 ty | throw "implication"
    let arg ← rewriteProof (← xs.mapM go) pre (fun _ => pure (intro "$holds" 0 []))
    asEquation t.w (subst [arg] post) (app p arg)
  | _ =>
    if let .ok (ty,p) := t.fact n then return ← asEquation t.w ty p
    let .call id _ := n
    if (t.vars.lookup id).isSome then
        let u ← v n
        return ← asEquation t.w (← typeAt t.w ⟨t.ctx,t.vars,[]⟩ u) u
    let p ← applyLemma t.w ⟨t.ctx,t.vars,[]⟩ t.rules n
    asEquation t.w p.expected p.term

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
  let .fam k ix ← computeAt 96 t.goal | throw "expected predicate"
  let (j,args,post) ← introduction t.w k ix
  let p ← proveFields {t with goal := ← computeAt 96 post} cmds
  return intro k j (args ++ [p])

-- Generalize hypotheses containing the scrutinized value. No premise
-- can change its type by an unchecked textual substitution.
def splitUnary (t : Tactic) (id : String) (zero : Node) (arg : String) (succ : Node)
    (run : Tactic → Node → E Expr) : E Expr := do
  let x ← t.value (.call id [])
  let ty ← typeAt t.w ⟨t.ctx,t.vars,[]⟩ x
  let .fam key [] := ty | throw "expected inductive type"
  let f ← family t.w.d key
  let [⟨[],[]⟩,⟨[.child _ []],[]⟩] := f.rows | throw "expected nullary and unary constructors"
  let n := t.facts.length
  let fs := t.facts.zipIdx.map fun ((_,ty,_),i) => Binder.mk shared (lift i ty)
  let all := quantify fs.reverse (lift n t.goal)
  let m := lam .many .index ty (abstractAt x all)
  let eqN ← eqKey t.w ty
  let branches ← [false,true].mapM fun pos => do
    let extra : Ctx := if pos then [⟨lin,fam eqN [.var 1,.var 0]⟩,
      ⟨shared,ty⟩,⟨lin,ty⟩] else []
    let z := if pos then intro key 1 [.var 1] else intro key 0 []
    let change := fun v => replaceAt (lift extra.length x) z 0 (lift extra.length v)
    let (g,post) := openPi (change all)
    let vs := t.vars.map fun (nm,v) => (nm,lift n (change v))
    let facts := t.facts.zipIdx.map fun ((name,ty,_),i) =>
      (name,lift n (change ty),Expr.var (n-i-1))
    let vars := if pos then (arg,.var (n+1))::vs else vs
    let p ← run {t with ctx := g ++ extra ++ t.ctx,vars,facts,goal := post} (if pos then succ else zero)
    let result := closeLam g p
    if !pos then return result
    let actual := replaceAt (lift 1 x) (intro key 1 [.var 0]) 0 (lift 1 all)
    let contextTy := abstractAt (.var 2) (lift 2 actual)
    let b := backward (← eqKey t.w ty) ty contextTy (.var 0) result
    return lam .once lin ty (.split (app (← rebuildData t.w 32 ty) (.var 0)) (lift 1 actual) b)
  return apps (elim key (Selection.inspect.routes f) m branches x) (t.facts.map fun (_,_,v) => v)

def inspectResult (t : Tactic) (rule : String) (arg : Node) (name : String)
    (cases : List Node) (run : Tactic → Node → E Expr) : E Expr := do
  let some part := t.rules.lookup rule | throw "unknown inspection rule"
  let x ← t.value arg
  let .fam key [_,result] ← specialize part.expected [x] | throw "expected result relation"
  let result ← computeAt 96 result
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
    let .pi _ _ pre post ← computeAt 96 (ob.scope.goal key j row holder) | throw "result predicate"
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
  | .call "cases" [.call n [],body] => t.splitUnary n body "$pred" body run
  | .call "cases" [.call n [],z,.call "next" [.call arg [],s]] =>
    t.splitUnary n z arg s run
  | .call "inspect" [.call p [],x,.call n [],.call "branches" bs] =>
    t.inspectResult p x n bs run
  | .call "haveEq" [.call n [],x,b] =>
    let p ← context n (t.equation x)
    run {t with facts := (n,p.ty,p.proof)::t.facts} b
  | .call "build" fields => t.introduce fields
  | _ => throw "unknown evidence instruction"


-- A pattern names the fields in telescope order, including one induction
-- hypothesis immediately after each recursive child.
def bindScope (t : Tactic) (g : Ctx) (names : List String) (target : Expr) : E Tactic := do
  unless g.length == names.length && names.eraseDups == names &&
      !names.any (fun n => (t.vars.lookup n).isSome) do throw s!"invalid branch binders {names}"
  let next := t.extend g
  let vs := names.zip ((List.range g.length).reverse.map Expr.var)
  return {next with vars := vs ++ next.vars,goal := target}

def part (t : Tactic) (n : Node) : E Part := do
  let .call key _ := n
  if (t.vars.lookup key).isNone && (t.rules.lookup key).isSome then
    return ← applyLemma t.w ⟨t.ctx,t.vars,[]⟩ t.rules n
  let x ← t.value n
  return ⟨← typeAt t.w ⟨t.ctx,t.vars,[]⟩ x,x⟩

partial def term (t : Tactic) (cmd : Node) : E Expr := do
  let w := t.w
  let goal := t.goal
  let sub := fun a => term {t with goal := a}
  match cmd with
  | .call "convert" [] => byConversion w goal
  | .call "takeArg" [.call x [],body] =>
    let .pi c b a r := goal | throw "expected function"
    return lam c b a (← (← t.bindScope [⟨b,a⟩] [x] r).term body)
  | .call "give" [a,b] =>
    let .sigma _ _ x y := goal | throw "expected pair"
    let u ← sub x a
    return pack goal u (← sub (subst [u] y) b)
  | .call "unpack" [z,.call x [],.call y [],body] =>
    let p ← t.part z
    let .sigma b c l r := p.expected | throw "expected pair premise"
    let m := abstractAt p.term goal
    let scope ← t.bindScope [⟨c,r⟩,⟨b,l⟩] [x,y] (← computeAt 96 (exposePair p.expected m))
    return .split p.term m (← scope.term body)
  | .call "retain" [z,.call x [],body] =>
    let v ← t.part z
    let a := v.expected
    let k ← eqKey w a
    let m := abstractAt (lift 2 v.term) (lift 2 goal)
    let s ← t.bindScope [⟨lin,fam k [lift 1 v.term,.var 0]⟩,⟨shared,a⟩] [x,x ++ "$eq"]
      (subst [.var 1] m)
    let proof := backward k a m (.var 0) (← s.term body)
    return .split (app (← rebuildData w 32 a) v.term) (lift 1 goal) proof
  | .call "shareEq" [e,.call x [],body] =>
    let p ← t.equation e
    let rel := fun l r => fam p.key [l,r]
    let diag := fun l r => sigma shared shared (rel l r) (lift 1 (rel l r))
    let m := lam .many .index p.a (lam .many .index p.a
      (lam .many .index (rel (.var 1) (.var 0)) (diag (.var 2) (.var 1))))
    let sameProof := reflAt p.key (.var 0)
    let arm := lam .once .index p.a (pack (diag (.var 0) (.var 0)) sameProof sameProof)
    let pair := elim p.key [[false]] m [arm] p.proof
    let s ← t.bindScope [⟨shared,lift 1 p.ty⟩,⟨shared,p.ty⟩] [x,x ++ "$copy"] (lift 2 goal)
    return .split pair (lift 1 goal) (← s.term body)
  | .call "byFields" [body] =>
    let .fam key ix ← computeAt 96 goal | throw "expected predicate"
    let (j,args,a) ← introduction w key ix
    return intro key j (args ++ [← sub (← computeAt 96 a) body])
  | .call "consume" [x,p] =>
    let v ← t.part x
    let .fam k [] := v.expected | throw "expected data"
    atArgument w k v.term goal (← t.term p)
  | .call "transportWith" [e,v,.call x [],body] =>
    let h ← t.equation e
    let p ← t.part v
    let implication := pi .once lin p.expected (lift 1 goal)
    let m := abstractAt h.x (← computeAt 96 implication)
    let .pi c b a r ← computeAt 96 (subst [h.y] m) | throw "expected implication"
    let u ← (← t.bindScope [⟨b,a⟩] [x] r).term body
    return app (backward h.key h.a m h.proof (lam c b a u)) p.term
  | .call "transport" [e,p] | .call "discardEq" [e,p] =>
    let h ← t.equation e
    let goal ← computeAt 96 goal
    let ctx := if cmd matches .call "discardEq" _ then lift 1 goal
      else abstractAt h.x goal
    return backward h.key h.a ctx h.proof (← sub (← computeAt 96 (subst [h.y] ctx)) p)
  | .call "byEq" [e] => return (← t.equation e).proof
  | .call "pointwise" [e] =>
    let h ← t.equation e
    let goal ← computeAt 96 goal
    continuations w goal h.ty h.proof
  | .call "solveBy" [x] =>
    let v ← t.part x
    let .fam key [] := v.expected | throw "expected data"
    solveFields w key (← computeAt 96 v.term) goal
  | .call "induct" [x] =>
    let v ← t.part x
    let .fam key [] := v.expected | throw "expected data"
    equationFold w key v.term goal
  | .call op (x::arms) =>
    if !["splitOn","inductionOn","eachCase"].contains op then return (← t.part cmd).term
    let v ← t.part x
    let .fam key [] := v.expected | throw "expected data"
    let f ← family w.d key
    let choice := if op == "inductionOn" then Selection.recurse else Selection.inspect
    let m := lam .many .index v.expected (abstractAt v.term goal)
    let rows ← if op == "eachCase" then do
      let [b] := arms | throw "one common branch required"
      unless f.rows.all (·.fields.isEmpty) do throw "expected enumeration"
      pure (List.replicate f.rows.length ([],b))
    else branches w key arms
    let obs ← obligations w.d t.ctx key choice m
    let bs ← ((obs.zip rows).zip f.rows.zipIdx).mapM fun ((ob,(ns,body)),row,j) => do
      let a ← computeAt 96 (ob.scope.goal key j row m)
      let s ← t.bindScope ob.scope.ctx ns a
      if op == "eachCase" then
        let val := intro key j []
        let vars := t.vars.map fun (n,u) => (n,replaceAt v.term val 0 u)
        return ← context (key ++ "/" ++ toString j) (term {s with vars} body)
      return ob.scope.abstractBody (← context (key ++ "/" ++ toString j) (s.term body))
    return elim key (choice.routes f) m bs v.term
  | _ => return (← t.part cmd).term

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
  let post ← computeAt 96 (ob.scope.goal k 0 row m)
  let t : Tactic := ⟨w,ob.scope.ctx ++ rest,vars ++ more,facts,rules,post⟩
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
