import Yuta.Surface.Window

/-! Guesses for what a Spec hides: the contents of its types, and the functions
that its laws then define. A guess is source text like any other. -/
namespace Surface

-- The heuristic search may have only one usable observer. Its short
-- unary paths do not define the finite solver's window.
namespace Window
-- From inside to outside, strip the innermost operation. Include the
-- whole path on a closed start, even when two starts have the same tuple.
private partial def path (i : Input) (e : Syn) : List String :=
  match unpack e with
  | some (f,[s]) =>
    if i.ops.any (fun d => d.name == f && result d == i.state && ty (d.params.headD default) == i.state)
    then f :: path i s else []
  | _ => []

private partial def terms : Syn → List Syn
  | .same _ a b => terms a ++ terms b
  | e@(.call _ _ xs) => e :: xs.flatMap terms
  | _ => []

def questions (i : Input) (obs : List FnDecl) : Option (List Field) := do
  let mut fields := []
  for o in obs do
    let pos ← o.params.findIdx? i.stateParam
    let out ← o.out
    let mut rows := [[]]
    for k in (o.params.eraseIdx pos).reverse do
      let vs ← i.values (ty k)
      guard (vs.length * rows.length ≤ 4096)
      rows := vs.flatMap fun x => rows.map (name x::·)
    let mut paths := [[]]
    for l in i.laws do
      for e in (l.out.toList ++ l.params.filterMap Param.ty).flatMap terms do
        let some (f,xs) := unpack e | continue
        let some s := xs[pos]? | continue
        if f != o.name then continue
        let ps := path i s
        let closed := !(s.refs []).any fun x => l.params.any fun p => p.name == x && ty p == i.state
        for n in List.range (ps.length + (if closed then 1 else 0)) do
          unless paths.contains (ps.take n) do paths := paths ++ [ps.take n]
    for ps in paths do
      let s := ps.foldr (fun f x => call f [x]) (name ":state")
      for row in rows do fields := fields ++ [Field.mk (call o.name (row.insertIdx pos s)) out pos]
  return fields

end Window

/-- Extra information used to read existential and conditional laws. -/
private structure View where
  type : String
  ctor : String
  fields : List Window.Field := []
  size : Nat := fields.length
  /-- Where no operation tells anything: the relation that says what a value
  stands for, and its place there. The fields are the other places. -/
  evidence : Option (String × Nat) := none

/-! Reading laws about states. A law may say that an operation gives some new
state and what is seen of that one, and it may do so under conditions:

    (d: Desk, free: holder(d, b) == Nobody): (e: Desk, lend(d, b, m) == Lent(e), (c: Book) -> holder(e, c) == ...)

Where a state is what is seen of it, `e` is known, and the law is one case of
`lend`. The conditions are the patterns of that case. -/

/-- One case of an operation: what is matched against what, and the result. -/
private structure Case where
  when_ : List (Syn × Pat)
  gives : Syn

/-- What a conclusion says, one part after another, with the names of what it
says to exist. -/
private partial def conclusions : Syn → List Syn × List String
  | .tuple _ (.mk _ _ x (some a)) b =>
    let (ps,xs) := conclusions b
    let (qs,ys) := conclusions a
    (qs ++ ps,(if x == "" then [] else [x]) ++ ys ++ xs)
  | .arrow _ _ _ t => conclusions t
  | t => ([t],[])

/-- Cases side by side as one term. What no case says stays a hole. -/
private partial def merge (datas : List DataDecl) (f : String) (rows : List Case) : StateT Nat Option Syn := do
  match rows with
  | [] =>
    let n ← get
    set (n+1)
    return .hole {file := "search", line := n, col := 300000} s!"{f}_rest{n}"
  | ⟨[],e⟩::_ => return e
  | ⟨(x,.ctor _ c _)::_,_⟩::_ =>
    let on := fun (r : Case) => r.when_.find? (·.1.text == x.text)
    let without := fun (r : Case) => {r with when_ := r.when_.filter (·.1.text != x.text)}
    let some t := datas.find? (·.ctors.any (·.any (·.name == c))) | failure
    let heads := (rows.filterMap fun r => match on r with | some (_,.ctor _ k _) => some k | _ => none).eraseDups
    let mut arms := []
    for k in heads do
      let some first := rows.findSome? (fun r => match on r with | some (_,p@(.ctor _ j _)) => if j == k then some p else none | _ => none) | failure
      let mine ← rows.filterMapM fun r => match on r with
        | none => return some r
        | some (_,p@(.ctor _ j qs)) => do
          if j != k then return none
          if p.text == first.text then return some (without r)
          -- The same constructor under other names.
          let .ctor _ _ ps := first | failure
          let some pairs := (qs.zip ps).mapM (fun | (.var _ y,.var _ z) => some (y,z) | _ => none) | failure
          let put := swap fun | .name _ y [] => (pairs.lookup y).map name | _ => none
          let some e := put r.gives | failure
          let some ws := (without r).when_.mapM (fun (y,p) => (put y).map (·,p)) | failure
          return some ⟨ws,e⟩
        | _ => failure
      arms := arms ++ [(first,← merge datas f mine)]
    if (t.ctors.getD []).any fun c => !heads.contains c.name then
      arms := arms ++ [(.wild {},← merge datas f (rows.filter fun r => (on r).isNone))]
    return .cases {} x "" arms
  | _ => failure

/-- An operation as the cases that the laws give, when every state in them is
known by what is seen of it. -/
private def cases (datas : List DataDecl) (fns : List FnDecl) (views : List View) (d : FnDecl) : Option FnDecl := do
  let typed := fun (x : Option Syn) => x.bind fun | .name _ t _ => views.find? (·.type == t) | _ => none
  let params := d.params.zipIdx.map fun (a,i) => if a.name == "" then s!"p{i}" else a.name
  let field := fun (i k : Nat) => s!"y{i}_{k}"
  let known := (d.params.zipIdx.filterMap fun (a,i) => (typed a.ty).map fun w => (params[i]?.getD "",i,w))
  guard (!known.isEmpty || (typed d.out).isSome)
  let read := swap fun e => known.findSome? fun (x,i,w) => w.fields.zipIdx.findSome? fun (q,k) =>
    if (Window.put q.q (name x)).any (·.text == e.text) then some (name (field i k)) else none
  let applied : Syn → Option (List Syn) := fun
    | .name _ g _ => if g == d.name then some [] else none
    | .call _ (.name _ g _) ys => if g == d.name then some ys else none
    | _ => none
  -- A relation says all that is seen of the value at one of its places.
  let related : Syn → Option (View × Syn × List Syn) := fun
    | .call _ (.name _ r _) xs => views.findSome? fun v => v.evidence.bind fun (q,at_) => if q == r then (xs[at_]?).map fun x => (v,x,xs.eraseIdx at_) else none
    | _ => none
  let rows := fns.zipIdx.filterMap fun (l,q) => do
    guard l.law
    let mut out ← l.out
    let mut given := l.params.filterMap (·.ty)
    while true do
      if let .arrow _ _ ps t := out then given := given ++ ps.filterMap (·.ty); out := t else break
    let (says,_) := conclusions out
    let state : View → (Syn → Bool) → Option Syn := fun v is => match v.evidence with
      | some _ => says.findSome? fun e => (related e).bind fun (_,x,xs) => if is x then some (call v.ctor xs) else none
      | none => do return call v.ctor (← v.fields.mapM fun q => says.findSome? fun
        | .same _ (.call _ (.name _ g _) xs) e => do
          let (o,params) ← Window.unpack q.q
          let at_ := q.position
          let row := (params.eraseIdx at_).map Syn.text
          guard (g == o && (xs[at_]?).any is)
          let by_ ← ((xs.eraseIdx at_).zip row).mapM fun
            | (.name _ x [],c) => if x == c then some none else if isUpper x then none else some (some (x,name c))
            | _ => none
          swap (fun | .name _ x [] => (by_.filterMap id).lookup x | _ => none) e
        | _ => none)
    -- The case is said by an equation, or by what is seen of the result.
    let (args,result) ← (says.findSome? fun | .same _ a b => (applied a).map (·,b) | _ => none) <|> do
      let v ← typed d.out
      let args ← says.findSome? fun e => (e :: (match e with | .same _ (.call _ _ xs) _ => xs | .call _ _ xs => xs | _ => [])).findSome? applied
      return (args,← state v fun x => (applied x).isSome)
    guard (args.length == params.length)
    let result ← swap (fun
      | .name _ x [] => if isUpper x || l.params.any (·.name == x) then none else views.findSome? fun v => state v fun y => y.text == x
      | _ => none) result
    -- The names of the law, as those of the operation or as new ones.
    let direct := args.zipIdx.filterMap fun (a,i) => match a with | .name _ x [] => if l.params.any (·.name == x) then some (x,i) else none | _ => none
    guard ((direct.map (·.1)).eraseDups.length == direct.length)
    let mut seen : List (String × Syn) := direct.map fun (x,i) => (x,name s!":{i}")
    let mut when_ := []
    for (a,i) in args.zipIdx do
      unless a matches .name _ _ [] && direct.any (·.2 == i) do when_ := when_ ++ [(name s!":{i}",← isPattern a)]
    for g in given do
      if let some (_,.name _ x [],xs) := related g then
        let some i := direct.lookup x | continue
        for (e,k) in xs.zipIdx do
          match e with
          | .name _ y [] =>
            if isUpper y then when_ := when_ ++ [(name (field i k),← isPattern e)]
            else if (seen.lookup y).isNone then seen := (y,name (field i k))::seen
          | _ => when_ := when_ ++ [(name (field i k),← isPattern e)]
      if let .same _ a b := g then
        if let some p@(.ctor ..) := isPattern b then when_ := when_ ++ [(a,p)]
        else if let some p@(.ctor ..) := isPattern a then when_ := when_ ++ [(b,p)]
    let own : String → String := fun x => if isUpper x || (seen.lookup x).isSome || !l.params.any (·.name == x) then x else s!"z{q}_{x}"
    let close : Syn → Option Syn := fun e => do
      let e ← swap (fun | .name _ x [] => (seen.lookup x) <|> (if own x == x then none else some (name (own x))) | _ => none) e
      let e ← swap (fun | .name _ x [] => (params.zipIdx.find? fun (_,i) => x == s!":{i}").map fun (y,_) => name y | _ => none) e
      read e
    return ({when_ := ← when_.mapM fun (e,p) => return (← close e,p.map own), gives := ← close result} : Case)
  guard !rows.isEmpty
  let (made,_) ← (merge datas d.name rows).run 0
  let used := made.refs []
  let body := known.foldr (fun (x,i,w) e =>
    if (List.range w.size).any fun k => used.contains (field i k) then
      .cases {} (name x) "" [(.ctor {} w.ctor ((List.range w.size).map fun k => .var {} (field i k)),e)] else e) made
  return {d with params := params.map (.mk d.pos none · none), out := none, body}

/-- What a Spec says about how its hidden types are chosen: the types, and the
functions that the choice already decides, and laws about the choice. -/
def choose (all : List Module) (s : Module) (constant : Bool) : List Item × List Item := Id.run do
  let hidden := s.items.filterMap fun | .data d => if d.ctors.isNone then some d else none | _ => none
  let fns := s.items.filterMap fun | .fn d => if d.body.isNone then some d else none | _ => none
  let datas := all.flatMap fun m => m.items.filterMap fun | .data d => some d | _ => none
  let head := Window.head
  let taken := datas.flatMap fun d => d.name :: (d.ctors.getD []).map (·.name)
  let upper := fun (x : String) => match x.toList with | c::cs => String.ofList (c.toUpper::cs) | [] => x
  let fresh := fun (x : String) (used : List String) =>
    ((x :: (List.range 100).map fun n => s!"{x}{n}").find? fun c => !used.contains c).getD x
  let holds := fun (t : String) (x : Syn) => (x.refs []).any fun y => y == t || datas.any fun d => d.name == y && (Item.data d).refs.contains t
  let mut used := taken
  let mut types := []
  let mut done := []
  let mut views : List View := []
  let mut shown := []
  -- A relation between a value and what can be seen says what the value stands for.
  let relates := fun (t : DataDecl) => hidden.findSome? fun r => do
    let at_ ← r.indices.findIdx? fun p => p.ty.any (·.text == t.name)
    let rest := r.indices.eraseIdx at_
    guard (!constant && t.indices.isEmpty && t.tparams.isEmpty && r.tparams.isEmpty && !rest.isEmpty)
    guard (rest.all fun p => p.name != "" && p.ty.any fun a => hidden.all fun h => !holds h.name a)
    return (r,at_,rest)
  for t in hidden do
    let own := fresh t.name (used.filter (· != t.name))
    let mut ctors := []
    let i : Window.Input := ⟨s,t.name,datas,fns.filter (!·.law),fns.filter (·.law)⟩
    let obs := i.ops.filter fun d => d.params.any i.stateParam &&
      d.tparams.length == t.tparams.length && d.out.any fun out =>
        !holds t.name out && d.params.all fun p => !(out.refs []).contains p.name
    let fields := if constant || !t.indices.isEmpty then [] else
      obs.flatMap fun o => (Window.questions i [o]).getD []
    if !fields.isEmpty then
      let params := fields.map fun q => Param.mk t.pos none "" (some q.out)
      ctors := [{pos := t.pos, name := own, fields := params}]
      for d in i.ops do
        if d.out.any (head · == t.name) || obs.any (·.name == d.name) then
          if let some f := Window.definition i fields own d then done := done ++ [.fn f]
      views := views ++ [{type := t.name, ctor := own, fields}]
    else if let some (r,at_,rest) := relates t then
      ctors := [{pos := t.pos, name := own, fields := rest.map fun p => .mk t.pos none "" p.ty}]
      views := views ++ [{type := t.name, ctor := own, size := rest.length, evidence := some (r.name,at_)}]
      let x := name ((r.indices[at_]?.map (·.name)).getD "")
      let e := (Param.mk t.pos none "evidence_" (some (call r.name (r.indices.map (name ·.name)))))
      shown := shown ++ [.fn {pos := t.pos, name := "stands_" ++ r.name, law := true, params := r.indices ++ [e]
                              out := some (.same {} x (call own (rest.map (name ·.name))))
                              body := some (.cases {} (name "evidence_") "" [(.ctor {} (fresh r.name (taken.filter (· != r.name))) (rest.map fun _ => .wild {}),name "refl")])}]
    else if let some (v,_,at_) := views.findSome? fun v => v.evidence.bind fun (r,at_) => if r == t.name then some (v,r,at_) else none then
      let rest := (t.indices.eraseIdx at_).map (name ·.name)
      ctors := [{pos := t.pos, name := own, fields := t.indices.eraseIdx at_, result := some (call t.name (rest.insertIdx at_ (call v.ctor rest)))}]
    else if !constant && t.indices.isEmpty && i.ops.any (fun d =>
        d.params.any i.stateParam && d.out.any fun o => head o != t.name && holds t.name o) then
      -- Stack.pop returns a state inside a visible constructor.
      for d in i.ops.filter (fun d => d.out.any (head · == t.name)) do
        let c := fresh (upper d.name) used
        used := used ++ [c]
        ctors := ctors ++ [{pos := d.pos, name := c, fields := d.params}]
        let xs := givenNames (all.flatMap fun m => m.items.map Item.name) d.params
        done := done ++ [.fn {d with params := xs.map (.mk d.pos none · none), out := none, body := some (call c (xs.map name))}]
    if ctors.all fun c => c.fields.any fun p => p.ty.any (holds t.name) then
      let result := if t.indices.isEmpty then none else some (call t.name (t.indices.map (name ·.name)))
      ctors := {pos := t.pos, name := own, fields := t.indices, result} :: ctors
      -- A total indexed relation supplies its own witness at the requested indices.
      if result.isSome then
        for d in i.ops do
          let some (.call _ (.name _ r _) args) := d.out | continue
          if r == t.name then
            let xs := givenNames (s.items.map Item.name) d.params
            done := done ++ [.fn {d with params := xs.map (.mk d.pos none · none), out := none, body := some (call own args)}]
    used := used ++ ctors.map (·.name)
    types := types ++ [Item.data {t with ctors := some ctors}]
  let known := done.filterMap fun | .fn d => some d.name | _ => none
  let rest := (fns.filter fun d => !d.law && !known.contains d.name).filterMap fun d => (cases datas fns views d).map .fn
  return (types ++ done ++ rest,shown)

end Surface
