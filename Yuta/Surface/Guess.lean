import Yuta.Surface.Versions
import Yuta.Surface.Print

/-! Guesses for what a Spec hides: the contents of its types, and the functions
that its laws then define. A guess is source text like any other. -/
namespace Surface

def name (x : String) : Syn := .name {} x []
def call (x : String) (xs : List Syn) : Syn := if xs.isEmpty then name x else .call {} (name x) xs

/-- A term as the pattern that it is the picture of. -/
partial def isPattern : Syn → Option Pat
  | .name p x [] => some (if isUpper x then .ctor p x [] else .var p x)
  | .call p (.name _ x []) xs => if isUpper x then (xs.mapM isPattern).map (.ctor p x) else none
  | .tuple p (.mk _ _ "" (some a)) b => do return .tuple p (← isPattern a) (← isPattern b)
  | _ => none

/-- How to guess a hidden type. `seen`: by what the operations tell about a
value, as far as they tell anything. `built`: by how the operations and laws
make a value. `point`: by one value. The first is the largest choice that the
functions can tell apart, the second the one that equates nothing. -/
inductive Choice | seen | built | point
  deriving BEq

/-- A hidden type kept as the answers of its operations: which operation, where
it takes the value, and its other arguments, for each field. -/
private structure View where
  type : String
  ctor : String
  told : List (String × Nat × List String) := []
  size : Nat := told.length
  /-- Where no operation tells anything: the relation that says what a value
  stands for, and its place there. The fields are the other places. -/
  evidence : Option (String × Nat) := none

/-- Replace what `f` answers for, in a term without binders. -/
partial def swap (f : Syn → Option Syn) (e : Syn) : Option Syn :=
  match f e with
  | some t => some t
  | none => match e with
    | .name .. => some e
    | .call p g xs => return .call p g (← xs.mapM (swap f))
    | .cases p x "" arms => do
      guard (arms.all fun (pat,_) => pat.binds.isEmpty)
      return .cases p (← swap f x) "" (← arms.mapM fun (pat,b) => do return (pat,← swap f b))
    | .tuple p (.mk q u "" (some a)) b => return .tuple p (.mk q u "" (some (← swap f a))) (← swap f b)
    | _ => none

/-- `match` on `xs` in order, with an answer for every row of constructors. -/
private def byRows (xs : List String) (rows : List (List String × Syn)) : Option Syn :=
  let last := xs.reverse.foldl (fun (arms : List (List String × Syn)) x =>
    (arms.map (·.1.dropLast)).eraseDups.map fun k =>
      (k,.cases {} (name x) "" <| (arms.filter (·.1.dropLast == k)).filterMap fun (row,e) => row.getLast?.map (.ctor {} · [],e))) rows
  last.head?.map (·.2)

/-- An operation that returns a value of such a type is defined by the laws that
say how each answer comes out of it. This is `fromLaws` with the observation in
the place of the pattern. -/
private def told (values : Syn → Option (List String)) (fns : List FnDecl) (views : List View) (d : FnDecl) : Option FnDecl := do
  let typed := fun (x : Option Syn) => x.bind fun | .name _ t _ => views.find? (·.type == t) | _ => none
  let v ← typed d.out
  guard v.evidence.isNone
  let params := d.params.zipIdx.map fun (a,i) => if a.name == "" then s!"p{i}" else a.name
  let subst := fun (by_ : List (String × Syn)) => swap fun | .name _ x [] => by_.lookup x | _ => none
  -- What is known of a parameter is read from its fields.
  let field := fun (i : Nat) (k : Nat) => s!"y{i}_{k}"
  let known := (d.params.zipIdx.filterMap fun (a,i) => (typed a.ty).map fun w => (params[i]?.getD "",i,w))
  let read := swap fun e => known.findSome? fun (x,i,w) => w.told.zipIdx.findSome? fun ((o,at_,row),k) =>
    if e.text == (call o ((row.map name).insertIdx at_ (name x))).text then some (name (field i k)) else none
  -- An argument that some law fixes is taken apart first.
  let calls : FnDecl → Option (List Syn) := fun l => do
    let .same _ (.call _ _ xs) _ ← l.out | none
    xs.findSome? fun | .call _ (.name _ g _) ys => if g == d.name then some ys else none | _ => none
  let apart := (List.range params.length).filter fun i => fns.any fun l => l.law && (calls l).any fun ys =>
    match (ys[i]? : Option Syn) with | some (.name _ c []) => isUpper c | _ => false
  let kinds ← apart.mapM fun i => (d.params[i]?).bind (·.ty) |>.bind values
  let choices := kinds.foldr (fun vs rest => vs.flatMap fun v => rest.map (v :: ·)) [[]]
  guard (choices.length ≤ 12)
  let rows ← choices.mapM fun choice => do
   let fixed := apart.zip choice
   let fields ← v.told.mapM fun (o,at_,row) => fns.findSome? fun l => do
    guard l.law
    let .same _ (.call _ (.name _ f _) xs) b ← l.out | none
    guard (f == o)
    let made ← xs[at_]?
    let args ← match made with
      | .name _ g _ => if g == d.name then some [] else none
      | .call _ (.name _ g _) ys => if g == d.name then some ys else none
      | _ => none
    let args ← args.zipIdx.mapM fun
      | (.name _ x [],i) => if !isUpper x then some x else if fixed.lookup i == some x then some s!":{x}{i}" else none
      | _ => none
    guard (args.eraseDups.length == args.length && args.length == params.length)
    let given ← ((xs.eraseIdx at_).zip row).mapM fun
      | (.name _ x [],c) => if x == c then some none else if isUpper x || args.contains x then none else some (some (x,name c))
      | _ => none
    -- Through names that no law writes, so that none is captured.
    let away := args.zipIdx.map fun (x,i) => (x,name s!":{i}")
    let back := params.zipIdx.map fun (x,i) => (s!":{i}",name x)
    subst (away ++ given.filterMap id) b >>= subst back >>= read
   return (choice,call v.ctor fields)
  let made ← byRows (apart.filterMap (params[·]?)) rows
  let used := made.refs []
  let body := known.foldr (fun (x,i,w) e =>
    if (List.range w.told.length).any fun k => used.contains (field i k) then
      .cases {} (name x) "" [(.ctor {} w.ctor ((List.range w.told.length).map fun k => .var {} (field i k)),e)] else e) made
  return {d with params := params.map (.mk d.pos none · none), out := none, body}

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
  let read := swap fun e => known.findSome? fun (x,i,w) => w.told.zipIdx.findSome? fun ((o,at_,row),k) =>
    if e.text == (call o ((row.map name).insertIdx at_ (name x))).text then some (name (field i k)) else none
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
      | none => do return call v.ctor (← v.told.mapM fun (o,at_,row) => says.findSome? fun
        | .same _ (.call _ (.name _ g _) xs) e => do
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

/-- The names of parameters where a body is made for them: a parameter without
one gets one that nothing else has. -/
def givenNames (used : List String) (ps : List Param) : List String :=
  let used := used ++ ps.map Param.name
  (ps.foldl (fun (xs,i) p => if p.name != "" then (xs ++ [p.name],i) else
    let i := ((List.range (used.length+1)).find? fun j => !used.contains s!"a{i+j}").getD 0 + i
    (xs ++ [s!"a{i}"],i+1)) ([],0)).1

/-- What a Spec says about how its hidden types are chosen: the types, and the
functions that the choice already decides, and laws about the choice. -/
def choose (all : List Spec) (s : Spec) (shape : Choice) : List Item := Id.run do
  let hidden := s.items.filterMap fun | .data d => if d.ctors.isNone then some d else none | _ => none
  let fns := s.items.filterMap fun | .fn d => if d.body.isNone then some d else none | _ => none
  let datas := all.flatMap fun m => m.items.filterMap fun | .data d => some d | _ => none
  let head : Syn → String := fun | .name _ x _ | .call _ (.name _ x _) _ => x | _ => ""
  let taken := datas.flatMap fun d => d.name :: (d.ctors.getD []).map (·.name)
  let upper := fun (x : String) => match x.toList with | c::cs => String.ofList (c.toUpper::cs) | [] => x
  let fresh := fun (x : String) (used : List String) =>
    ((x :: (List.range 100).map fun n => s!"{x}{n}").find? fun c => !used.contains c).getD x
  let holds := fun (t : String) (x : Syn) => (x.refs []).any fun y => y == t || datas.any fun d => d.name == y && (Item.data d).refs.contains t
  let equated := fns.flatMap fun l => match l.out with | some (.same _ a b) => [head a,head b] | _ => []
  -- The values of a type that has finitely many, none of them with a field.
  let values : Syn → Option (List String) := fun
    | .name _ x [] => (datas.find? (·.name == x)).bind (·.ctors) |>.bind fun cs =>
      if !cs.isEmpty && cs.all (·.fields.isEmpty) then some (cs.map (·.name)) else none
    | _ => none
  -- What stands beside an observation of something else is only its value.
  let plain := if shape != .seen then [] else fns.flatMap fun l => match l.out with
    | some (.same _ (.call _ (.name _ f _) xs) b) | some (.same _ b (.call _ (.name _ f _) xs)) =>
      if hidden.any fun t => fns.any fun d => d.name == f && !d.law && d.params.any (·.ty.any (head · == t.name)) && !d.out.any (head · == t.name) && !xs.isEmpty then [head b] else []
    | _ => []
  let mut used := taken
  let mut types := []
  let mut done := []
  let mut views : List View := []
  let mut shown := []
  -- A relation between a value and what can be seen says what the value stands for.
  let relates := fun (t : DataDecl) => hidden.findSome? fun r => do
    let at_ ← r.indices.findIdx? fun p => p.ty.any (·.text == t.name)
    let rest := r.indices.eraseIdx at_
    guard (shape == .seen && t.indices.isEmpty && t.tparams.isEmpty && r.tparams.isEmpty && !rest.isEmpty)
    guard (rest.all fun p => p.name != "" && p.ty.any fun a => hidden.all fun h => !holds h.name a)
    return (r,at_,rest)
  for t in hidden do
    -- What `d` tells of its value of `t`: one answer for each choice of the other arguments.
    let tells := fun (d : FnDecl) => do
      let out ← d.out
      guard (!d.law && d.tparams.length == t.tparams.length && !holds t.name out)
      let at_ ← d.params.findIdx? fun p => p.ty.any (head · == t.name)
      guard (d.params.all fun p => !(out.refs []).contains p.name)
      let .name _ _ args ← d.params[at_]?.bind (·.ty) | none
      guard (args.map Syn.text == d.tparams)
      let others ← (d.params.eraseIdx at_).mapM fun p => p.ty.bind values
      let rows := others.foldr (fun vs rest => vs.flatMap fun v => rest.map (v :: ·)) [[]]
      guard (rows.length ≤ 6)
      return (d,at_,out.map (fun x => ((d.tparams.zip t.tparams).lookup x).getD x) .hole,rows)
    let watched := if shape == .seen && t.indices.isEmpty then fns.filterMap tells else []
    let equated := if watched.isEmpty then equated.filter (!plain.contains ·) else equated
    let own := fresh t.name (used.filter (· != t.name))
    let mut ctors := []
    if !watched.isEmpty then
      let fields := watched.flatMap fun (_,_,out,rows) => rows.map fun _ => out
      ctors := [({pos := t.pos, name := own, fields := fields.map (.mk t.pos none "" <| some ·)} : Ctor)]
      let mut before := 0
      for (d,at_,_,rows) in watched do
        let xs := (List.range d.params.length).map fun i => fresh s!"a{i}" taken
        let slots := (List.range fields.length).map fun i => if before ≤ i && i < before + rows.length then .var {} s!"x{i}" else .wild {}
        let body := byRows (xs.eraseIdx at_) (rows.zipIdx.map fun (row,i) => (row,name s!"x{before+i}"))
        done := done ++ [.fn {d with params := xs.map (.mk d.pos none · none), out := none
                                     body := body.map fun e => .cases {} (name (xs[at_]?.getD "")) "" [(.ctor {} own slots,e)]}]
        before := before + rows.length
      views := views ++ [{type := t.name, ctor := own, told := watched.flatMap fun (d,at_,_,rows) => rows.map (d.name,at_,·)}]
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
    else if shape != .point && t.tparams.isEmpty && (shape == .built || t.indices.isEmpty) then
      -- Constructors are never equal, so what a law equates is none.
      for d in fns do
        let makes := d.tparams.isEmpty && d.out.any fun o => head o == t.name || shape == .built && !d.law && holds t.name o
        if makes && !(d.out.any (head · == t.name) && equated.contains d.name) then
          let c := fresh (upper d.name) used
          used := used ++ [c]
          ctors := ctors ++ [{pos := d.pos, name := c, fields := d.params, result := if t.indices.isEmpty then none else d.out}]
          if d.out.any (head · == t.name) && !d.law then
            let xs := givenNames (all.flatMap fun m => m.items.map Item.name) d.params
            done := done ++ [.fn {d with params := xs.map (.mk d.pos none · none), out := none, body := some (call c (xs.map (name ·)))}]
    -- Without a first value there is none at all.
    if shape != .built || t.indices.isEmpty then
      if ctors.all fun c => c.fields.any fun p => p.ty.any (holds t.name) then
        let first := {pos := t.pos, name := own, fields := t.indices, result := if t.indices.isEmpty then none else some (.call {} (name t.name) (t.indices.map (name ·.name)))}
        ctors := if fns.any (fun d => d.out.any (holds t.name)) || !t.indices.isEmpty then first :: ctors
          else ["0","1"].map fun n => {pos := t.pos, name := t.name ++ n, fields := []}
    used := used ++ ctors.map (·.name)
    types := types ++ [Item.data {t with ctors := some ctors}]
  let known := done.filterMap fun | .fn d => some d.name | _ => none
  let rest := (fns.filter fun d => !d.law && !known.contains d.name).filterMap fun d => ((told values fns views d) <|> cases datas fns views d).map .fn
  return types ++ done ++ rest ++ shown

end Surface
