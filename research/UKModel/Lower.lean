import YutaLang.ModelInput
import research.UKModel.Replay

namespace UKModel.Lower
open UK2 UK2.Expr YutaLang.Model
open YutaLang.Rows (Node)

abbrev Table := List (String × Expr)
structure World where
  d : Env
  types : Table := []
  tags : List (String × List String) := []
  terms : Table := []
  equalities : List (Expr × String) := []
  goals : Table := []
  predicates : List (String × String) := []

def World.typeName (w : World) (x : String) : E Expr := do
  let some a := w.types.lookup x | throw s!"unknown type {x}"
  return a

def World.ty (w : World) : Node → E Expr
  | .call "fnOf" [x,y] => do return pi .once lin (← w.ty x) (← w.ty y)
  | .call "pairOf" [x,y] => do return sigma lin lin (← w.ty x) (← w.ty y)
  | .call x [] => w.typeName x
  | .call x [.call y []] => w.typeName (x ++ "(" ++ y ++ ")")
  | _ => throw "unsupported type"

def World.eqFor (w : World) (a : Expr) : E World := do
  if w.equalities.any (·.1 == a) then return w
  let key := "$eq" ++ toString w.equalities.length
  let eq ← equality w.d key a
  let d ← declareData w.d key (← family eq key)
  return {w with d, equalities := (a,key)::w.equalities}

def World.register (w : World) (x key : String) (names : List String) : E World := do
  let f ← family w.d key
  unless f.rows.length == names.length do throw "constructor count"
  if w.types.lookup x |>.isSome then throw s!"duplicate type {x}"
  let a := fam key []
  World.eqFor {w with types := (x,a)::w.types, tags := (key,names)::w.tags} a

def World.put (w : World) (x : String) (t : Expr) : E World := do
  if (w.terms.lookup x).isSome || (w.predicates.lookup x).isSome || w.tags.any (·.2.contains x) then throw s!"duplicate symbol {x}"
  discard <| infer w.d 512 false [] t
  return {w with terms := (x,t)::w.terms}

-- Build a projection in the logical context. Never install it as an executable.
def projectField (w : World) (i : Input) (n a b : Node) : E World := do
  let .fam k [] ← w.ty a | throw "projection domain"
  let rows ← selectFields i.file a b
  let out ← w.ty b
  let m := lam .many .index (fam k []) out
  let f ← family w.d k
  let routes := Selection.inspect.routes f
  let some names := w.tags.lookup k | throw "unknown family"
  unless rows.map (·.ctor) == names do throw "constructor mismatch"
  let arms ← (rows.zip (f.rows.zip routes)).mapM fun (r,row,bits) => do
    let scope ← branchScope k row bits m
    unless scope.ctx.length == r.width && r.position < r.width do throw "field layout"
    return scope.abstractBody (.var (r.width-1-r.position))
  let project := lam .once lin (fam k []) (elim k routes m arms (.var 0))
  let some (_,eq) := w.equalities.find? (·.1 == out) | throw "unknown projection equality"
  -- Check an open computation rule for each constructor against the source
  -- field order. The ordering of branch binders is a separate concern.
  for (r,(row,j)) in rows.zip f.rows.zipIdx do
    let fields := row.fields.map fun field => (field.binding k).ty
    let args := (List.range fields.length).reverse.map Expr.var
    let some value := args[r.position]? | throw "projection position"
    let equation := fam eq [app project (intro k j args),value]
    let ty := fields.foldr (pi .once .index) equation
    let proof := fields.foldr (lam .once .index) (reflAt eq value)
    discard <| Request.fill ⟨[],ty⟩ w.d proof
    discard <| replay w.d ty proof 512
  w.put (← identOf n) project

-- Infer structural sharing only for eligible mathematical declarations.
-- The same stored-field check applies to lists, predicates and user data.
def declareShape (d : Env) (k : String) (f : Family) (eligible := true) : E Env :=
  if eligible && (storedSafe d.data (f.rows.flatMap Row.fields)).isOk then
    declareData d k f
  else declare d k f

-- Only explicitly checked inductive shapes and the explicit natural encoding are
-- candidates. Replay the registry in declaration order. The original
-- implementation project, field modes and global signatures stay unchanged.
def mathEnvironment (i : Input) : E Env := do
  let shapes := i.spec.filterMap fun
    | .call "shape" (.call x []::_) | .call "natural" (.call x []::_) => some x
    | _ => none
  let mut d : Env := {}
  for (k,isData,f) in i.project.env.families.reverse do
    let selected := i.project.keys.any fun key => key.label == k && shapes.contains key.root.name
    d ← if isData then declareData d k f else declareShape d k f selected
  let out := {d with globals := i.project.env.globals}
  out.audit
  return out

def base (i : Input) : E World := do
  let mut w : World := {d := ← mathEnvironment i}
  for k in i.project.keys do
    let some decl := i.file.types.find? (·.name == k.root.name) | throw "family"
    if let some arg := k.arg then
      unless i.codec.param == some arg.name do throw "specialization"
      w := {w with types := (k.root.name ++ "(" ++ arg.name ++ ")",fam k.label [])::w.types}
    w ← w.register k.root.name k.label (decl.ctors.map fun | .call c _ => c)
  for e in i.project.env.globals do
    let .definition t := e.source | throw "unresolved input"
    w ← w.put e.name (expanded i.project.env t)
  if let some (x,_,_) := i.codec.unary then
    let .fam k [] ← w.typeName x | throw "natural"
    let a := fam k []
    let d ← declareData w.d "$bit" ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩
    let bool := fam "$bit" []
    let flag := fun b => intro "$bit" b []
    let d ← declareData d "$holds" ⟨[bool],[⟨[],[flag 1]⟩]⟩
    w := {w with d, types := ("number",a)::w.types}
    w ← w.register "TruthBit" "$bit" ["noBit","yesBit"]
  return w

structure Scope where
  g : Ctx := []
  vars : Table := []
  calls : List (Node × Expr) := []

def Scope.extend (s : Scope) (g : Ctx) (vs : Table) : Scope :=
  ⟨g ++ s.g,vs ++ s.vars.map (fun (x,t) => (x,lift g.length t)),
    s.calls.map (fun (x,t) => (x,lift g.length t))⟩

def typeAt (w : World) (s : Scope) (t : Expr) : E Expr := do
  computeAt 96 (← infer w.d 512 false s.g t).ty

def branches (w : World) (key : String) (arms : List Node) : E (List (List String × Node)) := do
  let some names := w.tags.lookup key | throw "missing constructors"
  unless names.length == arms.length do throw "coverage"
  names.mapM fun name => do
    let [.call "arm" [.call _ fields,b]] := arms.filter (fun
      | .call "arm" [.call n _,_] => name == n | _ => false) | throw "coverage"
    let xs ← fields.mapM identOf
    unless xs.eraseDups == xs do throw "duplicate pattern binder"
    return (xs,b)

structure RecSite where
  name : String
  params : List String

partial def occurs (x : String) : Node → Bool
  | .call n xs => x == n || xs.any (occurs x)

def evidenceMode (w : World) (a : Expr) :=
  if shareShape w.d.data a then shared else lin

-- Recursive calls are replaced only at the original arguments with
-- the matched parameter replaced by a direct child.
partial def lower (w : World) (s : Scope) (node : Node) (out : Option Expr := none)
    (site : Option RecSite := none) : E Expr := do
  if let some t := s.calls.lookup node then return t
  let .call name args := node
  let go := fun n => lower w s n none none
  if let some t := s.vars.lookup name then
    return apps t (← args.mapM go)
  match name,args with
  | "matchOn",x::arms =>
    let some result := out | throw "match needs result type"
    let v ← go x
    let a ← typeAt w s v
    if let .sigma b c l r := a then
      if site.isSome then throw "recursive pair match"
      let .call "arm" [.call "pair" [_,.call h []],_] :: _ := arms | throw "pair pattern"
      if (s.vars.lookup h).isSome then throw "shadowed pair binder"
      let extended := s.extend [⟨c,r⟩,⟨b,l⟩] [(h,.var 0),("$fst",.var 1)]
      if let [.call "arm" [.call "pair" [.call u [],_],body]] := arms then
        unless u != h && (s.vars.lookup u).isNone do throw "duplicate pair binder"
        return .split v result (← lower w {extended with vars := (u,.var 1)::extended.vars} body (some result))
      let alts ← arms.mapM fun arm => do
        let .call "arm" [.call "pair" [pat,.call y []],body] := arm | throw "pair pattern"
        unless h == y do throw "inconsistent second binder"
        return Node.call "arm" [pat,body]
      return .split v result (← lower w extended (.call "matchOn" (.call "$fst" []::alts)) (some result))
    let .fam k [] := a | throw "expected data"
    let f ← family w.d k
    let m := lam .many .index a result
    let routes := (if site.isSome then Selection.recurse else Selection.inspect).routes f
    let rows ← branches w k arms
    let bs ← (rows.zip (f.rows.zip routes)).mapM fun ((names,body),row,bits) => do
      if names.any (fun nm => (s.vars.lookup nm).isSome) then throw "shadowed pattern"
      unless names.length == bits.length do throw "pattern arity"
      let scope ← branchScope k row bits m
      let mut next := s.extend scope.ctx (names.zip scope.originals.reverse)
      if let some recSite := site then
        let arg ← identOf x
        unless recSite.params.contains arg && !names.any recSite.params.contains do throw "recursive scope"
        for ((n,bit),slot) in (names.zip bits).zip scope.slots do
          if bit then
            let call := Node.call recSite.name (recSite.params.map fun y =>
              .call (if y == arg then n else y) [])
            next := {next with calls := (call,slot)::next.calls}
      return scope.abstractBody (← lower w next body (some result))
    return elim k routes m bs v
  | "forallOne",[v,t,p] | "forallIndex",[v,t,p] =>
    let a ← match w.ty t with
      | .ok ty => pure ty
      | .error _ => go t
    let x ← identOf v
    if (s.vars.lookup x).isSome then throw "shadowed parameter"
    let b ← lower w (s.extend [.index a] [(x,.var 0)]) p
    return if name == "forallOne" then pi .once lin a b else pi .many .index a b
  | "sharedPair",[x,y] => return sigma shared shared (← go x) (lift 1 (← go y))
  | "existsOf",[v,t,p] | "existsShared",[v,t,p] =>
    let a ← w.ty t
    let x ← identOf v
    if (s.vars.lookup x).isSome then throw "shadowed witness"
    return sigma (if name == "existsShared" then shared else lin) lin a (← lower w (s.extend [.index a] [(x,.var 0)]) p)
  | "tensor",[x,y] => return sigma lin lin (← go x) (lift 1 (← go y))
  | "both",[x,y] =>
    let a ← go x
    let b ← go y
    return sigma (evidenceMode w a) (evidenceMode w b) a (lift 1 b)
  | "implies",[x,y] => return pi .many shared (← go x) (lift 1 (← go y))
  | "same",[x,y] =>
    let u ← go x
    let a ← typeAt w s u
    let some (_,k) := w.equalities.find? (·.1 == a) | throw "missing equality"
    return fam k [u,← go y]
  | "pair",[x,y] =>
    let u ← go x
    let v ← go y
    return pack (sigma lin lin (← typeAt w s u) (← typeAt w s v)) u v
  | "leftOf",[x] | "rightOf",[x] =>
    let u ← go x
    let .sigma _ _ a b ← typeAt w s u | throw "expected pair"
    return if name == "leftOf" then .split u a (.var 1) else .split u b (.var 0)
  | "choose",[b,u,v] =>
    let t ← go u
    return elim "$bit" [[],[]] (lam .many .index (fam "$bit" []) (← typeAt w s t))
      [← go v,t] (← go b)
  | "holds",[b] => return fam "$holds" [← go b]
  | "lambda",[.call x [],body] =>
    let some (.pi c mode a b) := out | throw "expected function type"
    if (s.vars.lookup x).isSome then throw "shadowed parameter"
    return lam c mode a (← lower w (s.extend [⟨mode,a⟩] [(x,.var 0)]) body (some b))
  | "apply",[f,x] => return app (← go f) (← go x)
  | _,_ =>
    let xs ← args.mapM go
    if let some t := w.terms.lookup name then return apps t xs
    if let some key := w.predicates.lookup name then return fam key xs
    let [(key,cs)] := w.tags.filter (·.2.contains name) | throw s!"unknown or ambiguous symbol {name}"
    return intro key (cs.idxOf name) xs

def telescope (w : World) (args : Node) : E (List String × Scope) := do
  let .call "args" as := args | throw "parameters"
  let mut names := []
  let mut s : Scope := {}
  for a in as do
    let (x,t,mode) ← match a with
      | .call "indexArg" [.call x [],t] => pure (x,t,YutaUsage.Mode.index)
      | .call "reuseArg" [.call x [],t] => pure (x,t,shared)
      | .call x [t] => pure (x,t,lin)
      | _ => throw "argument"
    if names.contains x then throw "duplicate argument"
    let ty ← match w.ty t with
      | .ok v => pure v
      | .error _ => lower w s t
    names := names ++ [x]
    s := s.extend [⟨mode,ty⟩] [(x,.var 0)]
  return (names,s)

def quantify (g : Ctx) (body : Expr) := g.foldl (fun t b => pi .once b.mode b.ty t) body

def dataDecl (w : World) (n : Node) (ctors : List Node) : E World := do
  let x ← identOf n
  let key := "$data." ++ x
  let rows ← ctors.mapM fun | .call _ fields => do
    let fs ← fields.mapM fun a => do
      if a == n then return Field.child lin []
      return Field.stored ⟨lin,← w.ty a⟩
    return Row.mk fs []
  let d ← declareShape w.d key ⟨[],rows⟩
  World.register {w with d} x key (ctors.map fun | .call c _ => c)

-- A predicate defined by cases has one evidence constructor per arm.
-- The constructor concludes only at the very same scrutinee and parameters.
def predicate (w : World) (name : String) (params : List String) (s : Scope) (body : Node) :
    E World := do
  if (w.predicates.lookup name).isSome || (w.terms.lookup name).isSome ||
      w.tags.any (·.2.contains name) then throw "duplicate predicate"
  let key := "$prop." ++ name
  let types := s.g.reverse.map Binder.ty
  let xs := (List.range types.length).reverse.map Expr.var
  let fields := types.map fun a => Field.stored (.index a)
  let rows ← match body with
    | .call "matchOn" (.call x []::arms) => do
      let some (.fam k []) := types[params.idxOf x]? | throw "predicate argument"
      let f ← family w.d k
      let bs ← branches w k arms
      (bs.zipIdx.zip f.rows).mapM fun (((ns,b),j),row) => do
        let ts := row.fields.map fun t => (t.binding k).ty
        unless ts.length == ns.length && !ns.any params.contains do throw "predicate pattern"
        let ys := (List.range ts.length).reverse.map Expr.var
        let value := intro k j ys
        let other := (params.zip types).filter (·.1 != x)
        let os := (List.range other.length).reverse.map fun l => Expr.var (l+ts.length)
        let indices := (params.map fun p => if p == x then value else
          Expr.var (other.length-1-(other.map Prod.fst).idxOf p+ts.length))
        let vars := (ns.zip ys) ++ [(x,value)] ++ ((other.map Prod.fst).zip os)
        let tel := other.map Prod.snd ++ ts
        let evidence ← lower w ⟨tel.reverse.map Binder.index,vars,[]⟩ b
        let paramsOnly := other.map fun (_,t) => Field.stored (.index t)
        let exposed := ts.map fun t => Field.stored
          (if shareShape w.d.data t then ⟨shared,t⟩ else .index t)
        return Row.mk (paramsOnly ++ exposed ++ [.stored ⟨evidenceMode w evidence,evidence⟩])
          (indices.map (lift 1))
    | _ => do
      let evidence ← lower w s body
      pure [Row.mk (fields ++ [.stored ⟨lin,evidence⟩]) (xs.map (lift 1))]
  let f : Family := ⟨types,rows⟩
  let d ← declareShape w.d key f
  return {w with d, predicates := (name,key)::w.predicates}

def definition (w : World) (n args t body : Node) : E World := do
  let name ← identOf n
  let (params,s) ← telescope w args
  if t == .call "truth" [] then return ← predicate w name params s body
  let a ← w.ty t
  let w ← w.eqFor a
  let recSite := if occurs name body then some (RecSite.mk name params) else none
  let value ← lower w s body (some a) recSite
  same (← typeAt w s value) a
  w.put name (s.g.foldl (fun e b => lam .once b.mode b.ty e) value)

def goal (w : World) (n args body : Node) : E World := do
  let (_,s) ← telescope w args
  -- Arguments used solely to index an evidence family grant no capability.
  let g := match s.g with
    | b@⟨_,.fam k ix⟩::rest =>
      if w.predicates.any (·.2 == k) then
        b::rest.zipIdx.map (fun (v,j) => if ix.contains (.var j) then .index v.ty else v)
      else s.g
    | _ => s.g
  let target := quantify g (← lower w s body)
  same (← infer w.d 512 false [] target).ty (.univ 0)
  let x ← identOf n
  if (w.goals.lookup x).isSome then throw "duplicate goal"
  return {w with goals := (x,target)::w.goals}

def context (label : String) (r : E α) : E α := r.mapError (fun m => label ++ ": " ++ m)

private def elaborate (i : Input) (initial : World) (commands : List Node) : E World := do
  let mut w := initial
  for cmd in commands do
    match cmd with
    | .call "data" (n::cs) => w ← dataDecl w n cs
    | .call "field" [n,a,b] => w ← projectField w i n a b
    | .call "define" [n,args,t,b] => w ← context (← identOf n) (definition w n args t b)
    | .call "operation" _ => pure ()
    | .call "natural" _ | .call "shape" _ | .call "specialize" _ | .call "law" _
    | .call "lemma" _ | .call "prove" _ => pure ()
    | _ => throw "unsupported declaration"
  for cmd in commands do
    match cmd with
    | .call "law" [n,_,args,b] | .call "lemma" [n,args,b,_] =>
      if b matches .call "matchOn" _ then
        let (params,s) ← telescope w args
        let x := "$claim." ++ (← identOf n)
        let .call _ (scrut::arms) := b | throw "empty match"
        let a ← typeAt w s (← lower w s scrut)
        let scope := s.extend [.index a] [("$subject",.var 0)]
        w ← predicate w x (params ++ ["$subject"]) scope (.call "matchOn" (.call "$subject" []::arms))
        w ← goal w n args (.call x ((params.map fun v => .call v []) ++ [scrut]))
      else w ← context (← identOf n) (goal w n args b)
    | _ => pure ()
  w.d.audit
  return w

-- Freeze receiver goals before making any private term or proof visible.
def build (i : Input) : E World := do
  let full ← base i
  let names := i.spec.filterMap fun
    | .call "shape" (.call n []::_) | .call "natural" (.call n []::_) => some n
    | _ => none
  let visible := fun (k : String) => k == "$bit" ||
    i.project.keys.any (fun key => key.label == k && names.contains key.root.name)
  let (pub,priv) := full.terms.partition (fun t => i.file.exports.contains t.1)
  let (tags,hidden) := full.tags.partition (fun t => visible t.1)
  let (types,privateTypes) := full.types.partition (fun t => match t.2 with
    | .fam key _ => visible key
    | _ => false)
  let receiver ← elaborate i {full with terms := pub,tags,types} i.spec
  for (n,_) in privateTypes do
    if (receiver.types.lookup n).isSome then throw s!"private type collision {n}"
  let mut w := {receiver with tags := receiver.tags ++ hidden,types := receiver.types ++ privateTypes}
  for (n,t) in priv do w ← w.put n t
  elaborate i w i.evidence

end UKModel.Lower
