import Yuta.Surface.WindowSearch

/-! Induction on a visible input. A state here is an answer of an existing
fold, not an unknown implementation. Infinite fields stand for arbitrary
values throughout, including when checking the final goal. -/
namespace Surface.Window.Induction
open UK2

private def constructors (s : Signature) (t : String) : List Ctor :=
  ((s.i.data.find? (·.name == t)).bind (·.ctors)).getD []

private def recursive (s : Signature) (t : String) : Bool :=
  (constructors s t).any fun c => c.fields.any fun f => ty f == t

private def values (s : Signature) (t : String) : Err (List Expr) := do
  if recursive s t then throw s!"{t} has infinitely many values"
  s.values (.fam (s.key t) [])

private def sub (e : Syn) (env : List (String × Syn)) : Option Syn :=
  swap (fun | .name _ x [] => env.lookup x | _ => none) e

-- Read a defining equation in either direction, in the operation's
-- parameter order. The same substitution is used in the goals.
private def definitionFor (s : Signature) (f : FnDecl) : Option Syn :=
  s.i.laws.findSome? fun l => do
    let .same _ a b ← l.out | none
    [(a,b),(b,a)].findSome? fun (lhs,rhs) => do
      let (key,args) ← unpack lhs
      guard (key == f.name && args.length == f.params.length)
      let xs := args.map Syn.text
      guard (xs.eraseDups.length == xs.length && xs.length == l.params.length &&
        l.params.all fun q => xs.contains q.name)
      guard (!(rhs.refs []).any fun k => s.i.ops.any (·.name == k))
      sub rhs (xs.zip (f.params.map (name ·.name)))

private structure Context extends Signature where
  functions : List FnDecl
  bodies : List (String × Syn)

private partial def inlineOps (s : Context) (e : Syn) : Option Syn := do
  let (f,args) ← unpack e
  let args ← args.mapM (inlineOps s)
  if let some body := s.bodies.lookup f then
    let op ← s.i.ops.find? (·.name == f)
    sub body ((op.params.map Param.name).zip args)
  else return call f args

-- Only the call spine is read here. The bodies of functions, including
-- recursive eliminators, are the checked definitions from the kernel.
private partial def expression (s : Context) (e : Syn) : Err Expr := do
  let some (x,args) := unpack e | throw s!"unsupported expression {e.text}"
  let xs ← args.mapM (expression s)
  if let some f := s.w.defs.lookup (s.key x) then return xs.foldl Expr.app f
  for d in s.i.data do
    if let some j := (d.ctors.getD []).findIdx? (·.name == x) then
      return .intro (s.key d.name) j xs
  if xs.isEmpty then return .global x
  throw s!"unknown function {x}"

-- Use the same expanded kernel telescope as the hidden-state window.
-- Definitions inferred from equations are local to this proposal.
private def bindBody : List Param → Expr → Expr → Err Expr
  | [],_,b => pure b
  | q::qs,.pi k m a t,b => do
    return .lam k m a (abstractAt (.global q.name) (← bindBody qs t b))
  | _,_,_ => throw "cannot bind operation parameters"

private def withBodies (s : Context) : Err Context := do
  let defs ← s.i.ops.mapM fun f => do
    let some b := s.bodies.lookup f.name | throw "missing definition"
    let some e := s.w.fns.lookup (s.key f.name) | throw "missing declaration"
    let .done d := e.state | throw "incomplete declaration"
    return (s.key f.name,← bindBody f.params d.ty (← expression s b))
  return {s with w := {s.w with defs := defs ++ s.w.defs}}

private structure Goal where
  law : FnDecl
  witnesses : List String
  terms : List Syn
  premises : Row
  conclusion : Expr

private partial def calls (e : Syn) : List Syn :=
  match unpack e with
  | some (_,args) => e :: args.flatMap calls
  | none => match e with
    | .same _ a b => calls a ++ calls b
    | .tuple _ p b => p.ty.toList.flatMap calls ++ calls b
    | _ => []

private def witnesses : Syn → List String
  | .tuple _ p b => if p.name == "" then [] else p.name :: witnesses b
  | _ => []

private def goal (s : Context) (l : FnDecl) : Err Goal := do
  let (ps,t) ← s.info l
  let args := (l.params.zip ps).filterMap fun (q,a) =>
    if claim s.toSignature a then none else some (q.name,Expr.global q.name)
  let (hs,c) ← conditions l ps t args
  let some out := l.out | throw "missing law type"
  let types := out :: l.params.filterMap (·.ty)
  let terms := (types.flatMap calls).filterMap (inlineOps s)
  return ⟨l,witnesses out,terms,hs,c⟩

private def reflexive : Expr → Bool
  | .fam k ix => isEq k && match ix.reverse with
    | b::a::_ => a == b
    | _ => false
  | _ => false

private structure Focus where
  input : Param
  term : Syn
  resultType : String
  seeds : List Syn

-- Moving inwards across script constructors leaves a fold at the
-- recursive variable or at the recursive producer of a script.
private def focuses (s : Context) (g : Goal) : List Focus := Id.run do
  let mut out := []
  for e in g.terms do
    let some (k,args) := unpack e | continue
    let some f := s.functions.find? (·.name == k) | continue
    unless f.body.any (fun b => (b.refs []).contains k) do continue
    for (q,j) in f.params.zipIdx do
      let t := ty q
      unless recursive s.toSignature t do continue
      let some x := args[j]? | continue
      let wrap := fun a => call k (args.set j a)
      for a in calls x do
        let some (h,xs) := unpack a | continue
        let direct := g.law.params.any fun v => v.name == h && ty v == t
        let some vs := if direct then some [h] else (do
          let producer ← s.functions.find? (·.name == h)
          guard (result producer == t && producer.body.any (fun b => (b.refs []).contains h))
          return (producer.params.zip xs).filterMap fun (p,y) =>
            if recursive s.toSignature (ty p) then some y.text else none : Option (List String)) | continue
        for v in g.law.params do
          unless vs.contains v.name do continue
          let seeds := g.law.params.filterMap fun u =>
            if ty u == t && u.name != v.name then some (wrap (name u.name)) else none
          out := ⟨v,wrap a,result f,seeds⟩ :: out
  return out.reverse

private structure Point where
  value : Expr
  -- Field position, fresh variable and type of each forgotten value.
  tails : List (Nat × String × String)
  deriving Inhabited

private def product {α : Type} (xs : List (List α)) : Err (List (List α)) := do
  let mut rows := [[]]
  for vs in xs do
    if rows.length * vs.length > 4096 then throw "work limit"
    rows := rows.flatMap fun row => vs.map fun x => row ++ [x]
  return rows

private def domainOf (s : Signature) (t : String) (pre : String) : Err (List Point) := do
  let mut points := []
  for (c,j) in (constructors s t).zipIdx do
    let mut tails := []
    let mut fields := []
    for (f,i) in c.fields.zipIdx do
      if recursive s (ty f) then
        let x := s!"{pre}tail{i}"
        tails := tails ++ [(i,x,ty f)]
        fields := fields ++ [[Expr.global x]]
      else fields := fields ++ [← values s (ty f)]
    for args in ← product fields do
      points := ⟨.intro (s.key t) j args,tails⟩ :: points
      if points.length > 256 then throw "work limit"
  if points.isEmpty then throw s!"no constructors for {t}"
  return points.reverse

private def classify (points : List Point) (u : Expr) : Option (Point × List Expr) := do
  let .intro k j xs := u | none
  points.findSome? fun pt => do
    let tails ← pt.tails.mapM fun (i,_,_) => xs[i]?
    let cleared := pt.tails.foldl (fun vs (i,x,_) => vs.set i (.global x)) xs
    guard (pt.value == .intro k j cleared)
    return (pt,tails)

private def occurs (x : String) (e : Expr) := anyGlobal (· == x) e

private def reason (points : List Point) (msg : String) : String :=
  let ts := (points.flatMap fun pt => pt.tails.map fun (i,_,t) => s!"field {i+1} ({t})").eraseDups
  if ts.isEmpty then msg else msg ++ ", " ++ ", ".intercalate ts ++ " range over infinitely many values"

private structure Split where
  subject : String
  key : Expr
  domain : List Expr

private def splits (s : Signature) (ps : List Param) (es : List Expr) : Err (List Split) := do
  let mut out := []
  for q in ps do
    if es.any (occurs q.name) then
      out := out ++ [⟨q.name,.global q.name,← values s (ty q)⟩]
  return out

private def specialize (ds : List Split) (args : List Expr) (e : Expr) : Err Expr :=
  compute ((ds.zip args).foldl (fun t (d,v) => replace d.key v 0 t) e)

private structure Branch where
  pattern : String
  previous : List String
  splits : List Split
  body : List Expr

private def previousKey (child col : Nat) := Expr.global s!":previous{child}_{col}"

private def branches (s : Context) (g : Goal) (input : Param) (fs : List Focus)
    (domains : List (List Point)) (pre : String) (focus : List Expr) : Err (List Branch) := do
  let t := ty input
  let mut out := []
  for (c,j) in (constructors s.toSignature t).zipIdx do
    let ns := c.fields.zipIdx.map fun (_,i) => s!"{pre}arg{i}"
    let fields := (c.fields.zip ns).map fun (q,x) => Param.mk q.pos q.usage x q.ty
    let param := Expr.global input.name
    let node := Expr.intro (s.key t) j (ns.map Expr.global)
    let mut body ← focus.mapM fun e => compute (replace param node 0 e)
    let mut prev := []
    for q in fields.filter (fun q => ty q == t) do
      let before := body
      for (e,i) in focus.zipIdx do
        let subterm := replace param (.global q.name) 0 e
        body := body.map (replace subterm (previousKey prev.length i) 0)
      if body != before then prev := prev ++ [q.name]
    let mut ds := []
    for (f,domain) in fs.zip domains do
      for seed in f.seeds do
        let term ← compute (← expression s seed)
        let x := Expr.global s!":seed{ds.length}"
        let next := body.map (replace term x 0)
        if next != body then
          ds := ds ++ [Split.mk seed.text x (domain.map Point.value)]
          body := next
    ds := ds ++ (← splits s.toSignature (fields ++ g.law.params) body)
    out := ⟨app c.name ns,prev,ds,body⟩ :: out
  return out.reverse

private abbrev Names := List (String × Expr)

-- Solve existential fields by matching the computed constructor trees.
-- In particular, two occurrences of a witness must denote the same term.
private partial def unify (ws : List String) (env : Names) (a b : Expr) : Option Names := do
  if a == b then return env
  for (x,v) in [(a,b),(b,a)] do
    if let .global k := x then
      if ws.contains k then
        guard (!(ws.any fun n => occurs n v))
        if let some u := env.lookup k then
          guard (u == v)
          return env
        return (k,v)::env
  let .intro k j xs := a | none
  let .intro l i ys := b | none
  guard (k == l && i == j && xs.length == ys.length)
  (xs.zip ys).foldlM (fun e (x,y) => unify ws e x y) env

-- Each coordinate is one call in the condition. Keep the coordinates
-- correlated at a child, but allow independent observations at siblings.
private abbrev Joint := List Point

private def key (pt : Joint) := pt.map Point.value

private def tails (pt : Joint) := pt.flatMap Point.tails

private def childName (i : Nat) (x : String) := s!"{x}_at{i}"

private def atChild (i : Nat) (pt : Joint) : List Expr :=
  (key pt).map fun v => (tails pt).foldl (fun e (_,x,_) =>
    replace (.global x) (.global (childName i x)) 0 e) v

private structure Edge where
  branch : Nat
  inputs : List Joint
  args : List Expr
  dest : Joint
  payload : List Expr

-- Partition by the first child reached on the last round. Each combination
-- is evaluated once, including nullary branches on the initial round.
private def frontier (old fresh : List Joint) (width : Nat) (initial : Bool) :
    Err (List (List Joint)) := do
  if initial then return if width == 0 then [[]] else []
  let mut rows := []
  for i in List.range width do
    let domains := List.replicate i old ++ [fresh] ++ List.replicate (width-i-1) (old ++ fresh)
    rows := rows ++ (← product domains)
    if rows.length > 12000 then throw "work limit"
  return rows

private def close (domains : List (List Point)) (bs : List Branch) : Err (List Joint × List Edge) := do
  let mut old := []
  let mut fresh := []
  let mut edges := []
  let mut fuel := 12000
  for round in List.range 257 do
    let mut more := []
    for (b,i) in bs.zipIdx do
      for inputs in ← frontier old fresh b.previous.length (round == 0) do
        let mut body := b.body
        for (pt,j) in inputs.zipIdx do
          for (v,k) in (atChild j pt).zipIdx do
            body := body.map (replace (previousKey j k) v 0)
        for args in ← product (b.splits.map Split.domain) do
          if fuel == 0 then throw "work limit"
          fuel := fuel-1
          let parts ← (domains.zip body).mapM fun (points,e) => do
            let value ← specialize b.splits args e
            let some part := classify points value |
              throw (reason domains.flatten s!"{b.pattern} does not determine the finite fields")
            return part
          let dest := parts.map Prod.fst
          unless (old ++ fresh ++ more).any (fun x => key x == key dest) do
            more := more ++ [dest]
          edges := Edge.mk i inputs args dest (parts.flatMap Prod.snd) :: edges
    old := old ++ fresh
    fresh := more
    if fresh.isEmpty then break
  if old.isEmpty then throw "no starting case"
  return (old,edges.reverse)

-- The finite condition evaluator handles equations, relations and products.
-- An existential may also need an arbitrary (forgotten) field as witness.
private def conclude (s : Signature) (ws : List String) (t : Expr) : Err (Option Evidence) := do
  if ws.isEmpty then return ← explain s t
  let mut rest := t
  for x in ws do
    let .sigma _ _ _ b := rest | throw "expected a witness"
    rest ← compute (subst [.global x] b)
  if let .fam k ix := rest then
    if isEq k then
      let b::a::_ := ix.reverse | throw "malformed equality"
      if let some env := unify ws [] a b then
        if let some vs := ws.mapM (fun x => env.lookup x) then
          return some {source := "(" ++ ", ".intercalate (vs.map s.text ++ ["refl"]) ++ ")"}
      return none
  return (← s.values t).head?.map fun e => {source := s.text e}

private def statement (s : Context) (g : Goal) (input : Param) (fs : List Focus)
    (pre : String) : Err (String × String × Nat × Nat) := do
  let domains ← fs.zipIdx.mapM fun (f,i) => domainOf s.toSignature f.resultType s!"{pre}c{i}_"
  let count := domains.foldl (fun n d => n*d.length) 1
  if count > 256 then throw "work limit"
  let focus ← fs.mapM fun f => do compute (← expression s f.term)
  let bs ← branches s g input fs domains pre focus
  let (live,edges) ← close domains bs
  let rel := "Reach" ++ pre.capitalize
  let ctor := fun v => rel ++ "At" ++ toString (live.findIdx (fun pt => key pt == key v))
  let inv := pre ++ "holds"
  let params := g.law.params.filter fun p => fs.any fun f => (f.term.refs []).contains p.name
  let args := params.map Param.name
  let proof := fun (u : String) => app inv (args.map fun x => if x == input.name then u else x)
  let ctors := live.map fun pt =>
    let fields := (tails pt).map fun (_,x,t) => x ++ ": " ++ t
    app (ctor pt) fields ++ ": " ++ app rel ((key pt).map s.text) ++ "; "
  let indices := fs.zipIdx.map fun (f,i) => s!"{pre}r{i}: {f.resultType}"
  let data := "data " ++ app rel indices ++ " { " ++ String.join ctors ++ "}\n"
  let patternAt := fun (pt : Joint) (rename : String → String) =>
    app (ctor pt) ((tails pt).map fun (_,x,_) => rename x)
  let arms ← bs.zipIdx.mapM fun (b,i) => do
    let rows := edges.filter (·.branch == i)
    let subjects := b.previous.map proof ++ b.splits.map Split.subject
    let body ← dispatch subjects (rows.map fun e =>
      let pats := e.inputs.zipIdx.map fun (pt,j) => patternAt pt (childName j)
      (pats ++ e.args.map s.text,app (ctor e.dest) (e.payload.map s.text)))
    return (b.pattern,body)
  let params := params.map fun q => q.name ++ ": " ++ ty q
  let terms := fs.map fun f => f.term.text
  let lemma_ := "law " ++ app inv params ++ ": " ++ app rel terms ++ " { " ++
    casesOn input.name arms ++ " }\n"
  let abstract_ := fun (e : Expr) => focus.zipIdx.foldl
    (fun a (x,i) => replace x (previousKey 0 i) 0 a) e
  let goal_ := abstract_ g.conclusion
  let hs := g.premises.map fun (h,t) => (h,abstract_ t)
  let ds ← splits s.toSignature g.law.params (goal_ :: hs.map Prod.snd)
  let cases ← product (ds.map Split.domain)
  if cases.length * live.length > 12000 then throw "work limit"
  let finish ← live.mapM fun pt => do
    let atPoint := fun e => (key pt).zipIdx.foldl
      (fun a (v,i) => replace (previousKey 0 i) v 0 a) e
    let rows ← cases.mapM fun xs => do
      let eval := fun e => specialize ds xs (atPoint e)
      let some h ← implication s.toSignature hs eval (fun _ => do
          conclude s.toSignature g.witnesses (← eval goal_)) |
        throw (reason domains.flatten "a reachable tuple satisfies the premises but the conclusion could not be established")
      return (xs.map s.text,h.source)
    return (patternAt pt id,← dispatch (ds.map Split.subject) rows)
  return (data ++ lemma_,casesOn (proof input.name) finish,live.length,count)

private def context (all : List Module) (w : World) : Option Context := do
  let [m] := all | none
  guard (m.role == .spec)
  let ds := m.items.filterMap fun | .data d => some d | _ => none
  guard (ds.all (·.ctors.isSome))
  let fs := m.items.filterMap fun | .fn f => some f | _ => none
  let holes := fs.filter (·.body.isNone)
  let ops := holes.filter (!·.law)
  let laws := holes.filter (·.law)
  let s : Signature := ⟨⟨m,":none",ds,ops,laws⟩,w⟩
  guard (!laws.isEmpty && fs.any (fun f => f.body.any fun b => (b.refs []).contains f.name))
  let bodies ← ops.mapM fun f => do return (f.name,← definitionFor s f)
  return ⟨s,fs,bodies⟩

def propose (all : List Module) (w : World) : Err (Option (String × List String)) := do
  let some s := context all w | return none
  let s ← withBodies s
  let sourceText := s.i.spec.text
  if sourceText.length > 64000 then throw "work limit"
  let mut notes := []
  let mut proofs := []
  let mut proven := []
  for (l,j) in s.i.laws.zipIdx do
    let g ← goal s l
    if reflexive g.conclusion then
      proofs := proofs ++ [define l "refl"]
      continue
    let key := (l.params.map Param.name, l.params.map ty, (l.out.map Syn.text).getD "")
    if let some k := proven.lookup key then
      proofs := proofs ++ [define l (app k key.1)]
      continue
    let reads := (focuses s g).foldl (fun (xs : List Focus) f =>
      if xs.any (fun a => a.input.name == f.input.name && a.term.text == f.term.text) then xs else xs ++ [f]) []
    -- A producer inside an observation need not be retained itself.
    -- Try the outer calls first, then the joint tuple if both are required.
    let candidates := l.params.flatMap fun v => Id.run do
      let fs := reads.filter fun f => f.input.name == v.name
      if fs.isEmpty then return []
      let outer := fs.filter fun f => !fs.any fun other =>
        (calls other.term).drop 1 |>.any fun e => e.text == f.term.text
      if outer.length == fs.length then return [(v,fs)]
      return [(v,outer),(v,fs)]
    if candidates.isEmpty then throw s!"{l.name}: no visible recursive observation"
    let mut got := none
    let mut failure := ""
    -- Neither the induction hypothesis nor its pattern variables may
    -- capture a name used by the author.
    let mut pre := s!"window{j}_"
    for _ in List.range (sourceText.length+1) do
      unless sourceText.contains pre || sourceText.contains ("Reach" ++ pre.capitalize) do break
      pre := pre ++ "_"
    if candidates.length > 32 || notes.length ≥ 16 then throw s!"{l.name}: work limit"
    for (v,fs) in candidates do
      match statement s g v fs pre with
      | .ok (aux,body,n,m) =>
        got := some (aux,body,s!"{l.name}: {n} of {m} tuples in the invariant for {", ".intercalate (fs.map fun f => f.term.text)}")
        break
      | .error e =>
        if e == "work limit" then throw s!"{l.name}: {e}"
        failure := e
    let some (aux,body,note) := got | throw s!"{l.name}: {failure}"
    proven := (key,l.name)::proven
    proofs := proofs ++ [aux,define l body]
    notes := notes ++ [note]
  if notes.isEmpty then return none
  let spec := s.i.spec.name
  let impl := s.i.ops.map fun d => define d ((s.bodies.lookup d.name).getD default).text
  let (implementation,via) := if impl.isEmpty then ("","") else
    ("Impl Found" ++ spec ++ " : " ++ spec ++ " {\n" ++ String.join impl ++ "}\n", "(Found" ++ spec ++ ")")
  let source := implementation ++
    "Proof Shown" ++ spec ++ " : " ++ spec ++ via ++ " {\n" ++ String.join proofs ++ "}"
  if source.length > 1000000 then throw "work limit"
  return some (source,notes)

-- The table alone is never accepted. Use exactly the window certification
-- path, including reparsing both the proposal and the combined program.
def search (all : List Module) (w : World) : Err (Option (Filled build all × List String)) := do
  let some (source,notes) ← propose all w | return none
  let answer ← Window.check all {source}
  return some (answer,notes)

end Surface.Window.Induction
