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

private structure Goal where
  law : FnDecl
  witnesses : List Param
  left : Syn
  right : Syn

private def peel : Syn → Option (List Param × Syn)
  | .tuple _ q e => do
    guard (q.name != "")
    let (qs,b) ← peel e
    return (q::qs,b)
  | e => some ([],e)

private def goal (s : Context) (l : FnDecl) : Option Goal := do
  let (ws,.same _ a b) ← peel (← l.out) | none
  return ⟨l,ws,← inlineOps s a,← inlineOps s b⟩

private partial def calls (e : Syn) : List Syn :=
  match unpack e with
  | some (_,args) => e :: args.flatMap calls
  | none => []

private structure Focus where
  input : Param
  term : Syn
  resultType : String
  seeds : List Syn

-- Moving inwards across script constructors leaves a fold at the
-- recursive variable or at the recursive producer of a script.
private def focuses (s : Context) (g : Goal) : List Focus := Id.run do
  let mut out := []
  for e in calls g.left ++ calls g.right do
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

private def product (xs : List (List Expr)) : Err (List (List Expr)) := do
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
  previous : Option String
  splits : List Split
  body : Expr

private def branches (s : Context) (g : Goal) (f : Focus) (points : List Point)
    (pre : String) (focus : Expr) : Err (List Branch) := do
  let t := ty f.input
  let mut out := []
  for (c,j) in (constructors s.toSignature t).zipIdx do
    let ns := c.fields.zipIdx.map fun (_,i) => s!"{pre}arg{i}"
    let fields := (c.fields.zip ns).map fun (q,x) => Param.mk q.pos q.usage x q.ty
    let args := ns.map Expr.global
    let param := Expr.global f.input.name
    let mut body ← compute (replace param (.intro (s.key t) j args) 0 focus)
    let mut prev := none
    for q in fields.filter (fun q => ty q == t) do
      let subterm := replace param (.global q.name) 0 focus
      let next := replace subterm (.global ":previous") 0 body
      if next != body then
        if prev.isSome then throw "multiple recursive results are needed"
        prev := some q.name
        body := next
    let mut ds := []
    for seed in f.seeds do
      let term ← compute (← expression s seed)
      let x := Expr.global s!":seed{ds.length}"
      let next := replace term x 0 body
      if next != body then
        ds := ds ++ [Split.mk seed.text x (points.map Point.value)]
        body := next
    ds := ds ++ (← splits s.toSignature (fields ++ g.law.params) [body])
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

private def witnessText (s : Signature) (g : Goal) (a b : Expr) : Option String := do
  let xs := g.witnesses.map Param.name
  let env ← unify xs [] a b
  if xs.isEmpty then return "refl"
  let vs ← xs.mapM fun x => do return s.text (← env.lookup x)
  return "(" ++ ", ".intercalate (vs ++ ["refl"]) ++ ")"

private structure Edge where
  branch : Nat
  fromPoint : Option Expr
  args : List Expr
  dest : Point
  payload : List Expr

-- Least forward closure. A forgotten field is an open variable, never a
-- sample. Classification succeeds only when every retained field reduces.
private def close (points : List Point) (bs : List Branch) : Err (List Point × List Edge) := do
  let mut live := []
  let mut edges := []
  let mut todo := [none]
  let mut fuel := 12000
  for _ in List.range (points.length+1) do
    if todo.isEmpty then break
    let mut more := []
    for u in todo do
      for (b,i) in bs.zipIdx do
        unless b.previous.isSome == u.isSome do continue
        let body := match u with
          | some v => replace (.global ":previous") v 0 b.body
          | none => b.body
        for args in ← product (b.splits.map Split.domain) do
          if fuel == 0 then throw "work limit"
          fuel := fuel-1
          let value ← specialize b.splits args body
          let some (dest,payload) := classify points value |
            throw (reason points s!"{b.pattern} does not determine the finite fields")
          unless live.any (fun x : Point => x.value == dest.value) do
            live := live ++ [dest]
            more := some dest.value :: more
          edges := Edge.mk i u args dest payload :: edges
    todo := more
  if live.isEmpty then throw "no starting case"
  return (live,edges.reverse)

private def statement (s : Context) (g : Goal) (f : Focus) (pre : String) : Err (String × String × Nat × Nat) := do
  let points ← domainOf s.toSignature f.resultType pre
  let focus ← compute (← expression s f.term)
  let bs ← branches s g f points pre focus
  let (live,edges) ← close points bs
  let rel := "Reach" ++ pre.capitalize
  let ctor := fun v => rel ++ "At" ++ toString (live.findIdx (fun pt => pt.value == v))
  let inv := pre ++ "holds"
  let params := g.law.params.filter fun p => (f.term.refs []).contains p.name
  let args := params.map Param.name
  let proof := fun (u : String) => app inv (args.map fun x => if x == f.input.name then u else x)
  let relation := fun r => app rel [r]
  let ctors := live.map fun pt =>
    let fields := pt.tails.map fun (_,x,t) => x ++ ": " ++ t
    app (ctor pt.value) fields ++ ": " ++ relation (s.text pt.value) ++ "; "
  let data := "data " ++ rel ++ "(r: " ++ f.resultType ++ ") { " ++ String.join ctors ++ "}\n"
  let pattern := fun (pt : Point) => app (ctor pt.value) (pt.tails.map fun (_,x,_) => x)
  let arms ← bs.zipIdx.mapM fun (b,i) => do
    let rows := edges.filter (·.branch == i)
    let renderAt := fun v => dispatch (b.splits.map Split.subject)
      ((rows.filter (·.fromPoint == v)).map fun e =>
        (e.args.map s.text,app (ctor e.dest.value) (e.payload.map s.text)))
    let body ← match b.previous with
      | none => renderAt none
      | some x => do
        let choices ← live.mapM fun pt => do return (pattern pt,← renderAt (some pt.value))
        pure (casesOn (proof x) choices)
    return (b.pattern,body)
  let params := params.map fun q => q.name ++ ": " ++ ty q
  let lemma_ := "law " ++ app inv params ++ ": " ++ relation f.term.text ++ " { " ++
    casesOn f.input.name arms ++ " }\n"
  let abstract_ := fun e => do
    let t ← compute (← expression s e)
    pure (replace focus (.global ":previous") 0 t)
  let a ← abstract_ g.left
  let b ← abstract_ g.right
  let ds ← splits s.toSignature g.law.params [a,b]
  let cases ← product (ds.map Split.domain)
  if cases.length * live.length > 12000 then throw "work limit"
  let finish ← live.mapM fun pt => do
    -- Try the open goal first, keeping any irrelevant arguments symbolic.
    let atPoint := fun e => replace (.global ":previous") pt.value 0 e
    if let some h := witnessText s.toSignature g (← compute (atPoint a)) (← compute (atPoint b)) then
      return (pattern pt,h)
    let rows ← cases.mapM fun xs => do
      let inst := fun e => specialize ds xs (atPoint e)
      let some h := witnessText s.toSignature g (← inst a) (← inst b) |
        throw (reason points "the reachable observations do not imply the goal")
      return (xs.map s.text,h)
    return (pattern pt,← dispatch (ds.map Split.subject) rows)
  return (data ++ lemma_,casesOn (proof f.input.name) finish,live.length,points.length)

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
  let sourceText := s.i.spec.text
  if sourceText.length > 64000 then throw "work limit"
  let mut notes := []
  let mut proofs := []
  let mut proven := []
  for (l,j) in s.i.laws.zipIdx do
    let some g := goal s l | return none
    if g.left.text == g.right.text then
      proofs := proofs ++ [define l "refl"]
      continue
    let key := (l.params.map Param.name, (l.out.map Syn.text).getD "")
    if let some k := proven.lookup key then
      proofs := proofs ++ [define l (app k key.1)]
      continue
    let candidates := focuses s g
    if candidates.isEmpty then return none
    let mut got := none
    let mut failure := ""
    -- Neither the induction hypothesis nor its pattern variables may
    -- capture a name used by the author.
    let mut pre := s!"window{j}_"
    for _ in List.range (sourceText.length+1) do
      unless sourceText.contains pre || sourceText.contains ("Reach" ++ pre.capitalize) do break
      pre := pre ++ "_"
    if candidates.length > 32 || notes.length ≥ 16 then throw s!"{l.name}: work limit"
    for f in candidates do
      match statement s g f pre with
      | .ok (aux,body,n,m) =>
        got := some (aux,body,s!"{l.name}: {n} of {m} tuples in the invariant for {f.term.text}")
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
