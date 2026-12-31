import Yuta.Surface.WindowRows

namespace Surface.Window
open Yuta.Term

/-- Build a decision tree in parameter order from a finite graph. -/
def dispatch (ps : List String) (rows : List (List String × String)) : Err String := do
  match ps with
  | [] =>
    let some (_,body) := rows.head? | throw "empty branch"
    return body
  | x::xs =>
    let keys := (rows.filterMap (·.1.head?)).eraseDups
    let arms ← keys.mapM fun key => do
      let rest := rows.filterMap fun (args,body) =>
        if args.head? == some key then some (args.drop 1,body) else none
      return (key,← dispatch xs rest)
    return casesOn x arms

def fieldsOf (p : Problem) : Option (List Field) := do
  p.window.mapM fun w => do
    let o := p.sensor w
    let pos ← o.fn.params.findIdx? p.i.stateParam
    let out ← o.fn.out
    let q ← (parseTerm (term "windowSlot" w)).toOption
    let q ← swap (fun | .name _ "windowSlot" [] => some (name ":state") | _ => none) q
    return ⟨q,out,pos⟩

def productCtor (p : Problem) :=
  app p.i.state (p.window.map fun w => result (p.sensor w).fn) ++ ";"

-- When an index variable occurs several times in a constructor result,
-- its occurrences must agree. Use these equations to propose symbolic
-- cells and the same constructor to prove the original condition.
private partial def symbolic (i : Input) (t : Syn) : Option (List Syn × Syn) := do
  if let .tuple p (.mk q u "" (some a)) b := t then
    let (xs,l) ← symbolic i a
    let (ys,r) ← symbolic i b
    return (xs ++ ys,.tuple p (.mk q u "" (some l)) r)
  if let .same .. := t then return ([t],name "refl")
  let (r,args) ← unpack t
  let cs ← (i.data.find? (·.name == r)).bind (·.ctors)
  cs.findSome? fun c => do
    let (_,ix) ← c.result.bind unpack
    let mut eqs := []
    let mut fields := []
    let mut bound : List (String × Syn) := []
    for field in c.fields do
      if let some (.same pos a b) := field.ty then
        let arg := fun (e : Syn) => swap (fun | .name _ x [] => bound.lookup x | _ => none) e
        eqs := eqs ++ [Syn.same pos (← arg a) (← arg b)]
        fields := fields ++ [name "refl"]
        continue
      let vals := (ix.zip args).filterMap fun (e,v) => if e.text == field.name then some v else none
      let first::rest := vals | none
      -- Prefer a read to an open match expression when both denote
      -- the same index: matching the state then exposes the actual field.
      let val := (vals.find? fun v => i.ops.any (·.name == head v)).getD first
      fields := fields ++ [val]
      bound := (field.name,val)::bound
      eqs := eqs ++ rest.map fun v => Syn.same {} first v
    guard (!eqs.isEmpty)
    return (eqs,call c.name fields)

-- A symbolic table avoids materialising the Cartesian product. It uses the
-- same grounded signature and question order as the enumerating path.
def direct (p : Problem) : Option Proposal := do
  let i := p.i
  guard (!p.window.isEmpty && p.columns.all fun c => c.observer || c.transition)
  let fields ← fieldsOf p
  guard (p.rules.all (·.premises.isEmpty))
  let claims ← i.laws.mapM fun l => l.out.bind (symbolic i)
  let eqs := (i.laws.zip claims).flatMap fun (l,es,_) => es.map fun e => {l with out := some e}
  let pat := app i.state (fields.zipIdx.map fun (_,j) => s!"w{j}")
  let impl ← i.ops.mapM fun f => do
    let d ← definition {i with laws := eqs} fields i.state f
    return define d (← d.body).text
  let proof ← (i.laws.zip claims).mapM fun (l,es,h) => do
    let .same _ a b ← es.head? | none
    let args ← [a,b].findSome? fun x => do
      let (o,xs) ← unpack x
      let c ← p.sensors.find? (·.fn.name == o)
      return xs.eraseIdx (c.fn.params.findIdx i.stateParam)
    let mut body := h.text
    for x in args do
      if let some q := l.params.find? (·.name == x.text) then
        body := casesOn q.name ((← i.values (ty q)).map (·,body))
    if let some q := l.params.find? i.stateParam then body := casesOn q.name [(pat,body)]
    return define l body
  return i.propose (productCtor p) impl proof

private def bodyAt (p : Problem) (c : Column) (row : Row) (v : Vector) : Err Expr := do
  let some value := (if c.observer then p.field v [c.key] else row.lookup c.key)
    | throw s!"missing cell {c.key}"
  return value

-- A state is described by the questions in the Spec, including the
-- derived ones that distinguish otherwise identical rows. Use s before
-- the operation and t locally inside each returned state.
private def observations (p : Problem) (x : String) (v : Vector) (other : Vector := []) : String :=
  ", ".intercalate ((p.window.zip v).zipIdx.filterMap fun ((w,u),j) =>
    if other[j]? == some u then none else some (term x w ++ " == " ++ p.text u))

-- Compare corresponding result slots. A reply stays visible even when
-- both choices give it. A state with no differing observations drops out.
private partial def differences (p : Problem) (u other : Expr) : Option String :=
  match u,other with
  | .intro ":state" _ v, .intro ":state" _ w =>
    if v == w then none else some ("{" ++ observations p "t" v w ++ "}")
  | .pack _ x y, .pack _ a b =>
    match differences p x a, differences p y b with
    | some l,some r => some ("(" ++ l ++ ", " ++ r ++ ")")
    | l,none => l
    | none,r => r
  | .intro k j xs, .intro f i ys =>
    if k == f && j == i && !(targets u).isEmpty then
      some (app (p.w.ctorName k j) ((xs.zip ys).map fun (x,y) => (differences p x y).getD "_"))
    else some (render p.w (fun v => "{" ++ observations p "t" v ++ "}") u)
  | _,_ => some (render p.w (fun v => "{" ++ observations p "t" v ++ "}") u)

private def choice (p : Problem) (roots : Row) (input : Option Vector) (op : String)
    (row alt : Row) (chosen other : Expr) :=
  let condition := input.map (observations p "s" ·) |>.getD ""
  let context := if condition.isEmpty then "" else "when " ++ condition ++ ", "
  let rules := p.rules.filter fun r =>
    if input.isSome then (r.localKeys p).contains op else r.variable_.isNone && r.rootKeys.contains op
  let value := fun (cells : Row) (x y : Expr) =>
    let names := (rules.flatMap fun r =>
      let proof := r.proof p (if input.isSome then roots else cells) (input.getD []) cells
      ((proof.toOption.join).map Evidence.constructors).getD []).eraseDups
    let label := if names.isEmpty then "" else " [" ++ ", ".intercalate names ++ "]"
    (differences p x y).getD "{}" ++ label
  let selected := value row chosen other
  context ++ applyAt op "s" ++ " may be " ++ selected ++ " or " ++ value alt other chosen ++ ", chose " ++ selected

-- Restrict large graphs to the closure of the chosen roots before printing.
private def reachable (t : Table) : List (Vector × Row) := Id.run do
  if t.rows.length ≤ 32 then return t.rows
  let mut seen := t.roots.flatMap fun (_,x) => targets x
  if seen.isEmpty then seen := (t.rows.take 1).map Prod.fst
  for _ in List.range t.rows.length do
    let next := (seen ++ seen.flatMap fun v => ((t.rows.lookup v).getD []).flatMap fun (_,x) => targets x).eraseDups
    if next.length == seen.length then break
    seen := next
  return t.rows.filter fun (v,_) => seen.contains v

def emit (p : Problem) (t : Table) (complete : Bool) : Work Proposal := do
  let rows := reachable t
  let live := rows.map Prod.fst
  if live.length > 128 then throw "work limit"
  let full := complete && live.length == t.rows.length && t.dead.isEmpty
  let tag := fun v => if full then app p.i.state (v.map p.text) else "W" ++ toString (live.idxOf v)
  let ctors := if full then productCtor p else String.join (live.map fun v => tag v ++ "; ")
  let text := render p.w tag
  let mut impl := []
  for f in p.i.ops do
    let input := f.params.find? p.i.stateParam
    let params := input.toList ++ f.params.filter (!p.i.stateParam ·)
    let mut branches := []
    for (v,row) in (if input.isSome then rows else [([],t.roots)]) do
      for c in p.columns.filter (·.fn.name == f.name) do
        let args := (if input.isSome then [tag v] else []) ++ c.args.map p.text
        let answer ← MonadExcept.ofExcept (bodyAt p c row v)
        branches := (args,text answer)::branches
    let body ← MonadExcept.ofExcept (dispatch (params.map Param.name) branches.reverse)
    impl := define f body::impl
  let mut proofs := []
  for l in p.i.laws do
    let rules := p.rules.filter (·.law.name == l.name)
    let some first := rules.head? | throw s!"{l.name}: no ground instance"
    let mut branches := []
    for (v,row) in (if first.variable_.isSome then rows else [([],[])]) do
      for r in rules do
        spend
        let some h ← MonadExcept.ofExcept (r.proof p t.roots v row) | throw s!"{l.name}: missing evidence"
        let args := (if r.variable_.isSome then [tag v] else []) ++ r.fixed.map Prod.snd
        branches := (args,h.source)::branches
    let body ← MonadExcept.ofExcept (dispatch (first.variable_.toList ++ first.fixed.map Prod.fst) branches.reverse)
    proofs := define l body::proofs
  let mut notes := []
  let plan := schedule p false
  for (v,row) in rows do
    for (a,u) in row.reverse do
      if let some alt ← witness p plan t.roots live v (some (a,u)) then
        let some other := alt.lookup a | continue
        notes := choice p t.roots (some v) a row alt u other :: notes
  for (x,u) in t.roots do
    let alt ← if mixed p then do
        let (other,_) ← solution p (t.rows.map Prod.fst) (some (x,u))
        pure (other.map Table.roots)
      else startsFor p (t.rows.map Prod.fst) (some (x,u)) (fun r => pure (some r))
    if let some cells := alt then
      if let some other := cells.lookup x then
        notes := choice p t.roots none x t.roots cells u other :: notes
  let mut fixed := []
  if notes.isEmpty && complete && !t.roots.isEmpty then
    let roots := t.roots.reverse.filterMap fun (a,u) => (target u).map (a,·)
    let samples := roots ++ roots.flatMap fun (x,v) =>
      ((rows.lookup v).getD []).reverse.filterMap fun (a,u) => (target u).map (applyAt a x,·)
    for f in (p.sensors.map (·.fn.name)).eraseDups do
      let asks := p.sensors.filter (·.fn.name == f)
      let answers := samples.flatMap fun (x,v) =>
        asks.filterMap fun c => (p.field v [c.key]).map fun u => applyAt c.key x ++ " == " ++ p.text u
      unless answers.isEmpty do fixed := fixed ++ [p.i.spec.name ++ "." ++ f ++ ": " ++ ", ".intercalate (answers.take 4)]
  return {p.i.propose ctors impl.reverse proofs.reverse notes.reverse with fixed}

end Surface.Window
