import Yuta.Surface.Search

/-! Whether a Spec contradicts itself. A Spec is a context `Γ` of holes, and it
contradicts itself when `Γ ⊢ t : Never` for some `t`. Nothing can fill such a
Spec. Here `t` is one more hole, and what is found is source text that has to
pass like any other proof.

`prove` works back from a goal, and `Never` gives it nothing to work with. This
search goes forward: from the terms that `Γ` has it makes more, `Γ ⊢ s : A`,
until one of them has a type without values. Constructors, functions, laws and
hypotheses are all used in the same way, as things that take arguments. -/
namespace Surface
namespace Conflict
open UK2 UK2.Expr

/-- A line for people. Its reasons are other lines and laws. -/
structure Said where
  gives : List String
  uses : List String
  says : Option (String × String)
  /-- How many cases it stands in. -/
  depth : Nat := 0

/-- One line of the proof. -/
structure Line where
  /-- The names it gives. -/
  gives : List String
  wrap : Syn → Syn
  uses : List String
  /-- The laws of `Γ` that it uses itself. -/
  laws : List String := []
  /-- For people: what holds now, and the law it is, if it is one. -/
  says : Option (String × String) := none

/-- A proved proposition. In terms it is the constant of its name. -/
structure Fact where
  name : String
  ty : Expr
  deriving Inhabited

/-- `from_ == to_`, used from left to right. -/
structure Rule where
  name : String
  ty : Expr
  from_ : Expr
  to_ : Expr

/-- Something that takes arguments. `key` is the law, if it is one. -/
structure Maker where
  key : String
  law : Bool
  params : List Expr
  out : Expr
  /-- The value, for what is no proposition. -/
  value : List Expr → Expr
  name : String

structure Value where
  ty : Expr
  term : Expr
  size : Nat

structure St where
  w : World
  mods : List String
  /-- Names in the program. -/
  taken : List String := []
  never : String := "Never"
  lines : List Line := []
  facts : List Fact := []
  rules : List Rule := []
  makers : List Maker := []
  pool : List Value := []
  /-- Types already proved, as they were before any later equation. -/
  known : Std.HashSet String := {}
  /-- Laws with the arguments they were used at. -/
  tried : Std.HashSet String := {}
  next : Nat := 0
  /-- Laws proved by induction on the way. -/
  lemmas : List FnDecl := []
  /-- Steps that may still be taken. -/
  left : Nat := 4000
  /-- What closes the goal, once it is found. -/
  done : Option (Syn × List String) := none

abbrev F := StateM St

private def name (x : String) : Syn := .name {} x []
private def call (x : String) (xs : List Syn) : Syn := if xs.isEmpty then name x else .call {} (name x) xs

private def fresh (x : String) : F String := do
  let s ← get
  let n := ((List.range' (s.next+1) 1000).find? fun n => !s.taken.contains s!"{x}{n}").getD (s.next+1)
  set {s with next := n}
  return s!"{x}{n}"

private def norm (w : World) (t : Expr) : Option Expr := (compute (expand w.defs t)).toOption

private def quote (w : World) (t : Expr) : Option Syn := (parseTerm (w.print [] t)).toOption

private def line (l : Line) : F Unit := modify fun s => {s with lines := s.lines ++ [l]}

private partial def weight : Expr → Nat
  | .fam _ xs | .intro _ _ xs => xs.foldl (fun n x => n + weight x) 1
  | .app f x | .split f _ x => weight f + weight x
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t => 1 + weight a + weight t
  | .pack _ x y => 1 + weight x + weight y
  | .elim _ _ _ bs x => bs.foldl (fun n x => n + weight x) (1 + weight x)
  | _ => 1

private def occurs (p t : Expr) : Bool := replace p (.univ 0) 0 t != t

private def sides (t : Expr) : Option (Expr × Expr) :=
  match t with
  | .fam k ix => if isEq k then do return (← ix[ix.length-2]?,← ix.getLast?) else none
  | _ => none

private def built : Expr → Bool | .intro .. | .pack .. => true | _ => false

/-- Whether a type says something about its indices. Two proofs of one
proposition are not told apart; two values of a plain type are. -/
private def isClaim (w : World) : Expr → Bool
  | .fam k ix => isEq k || ((w.instOf k ix).any fun i => ix.length > i.sort.length) || (w.instOf k ix).isNone
  | _ => true

/-- Which way an equation is used. Values are simplest. -/
private def oriented (f : Fact) : Option Rule := do
  let (a,b) ← sides f.ty
  let forth : Rule := ⟨f.name,f.ty,a,b⟩
  let back : Rule := ⟨f.name,f.ty,b,a⟩
  let better := fun x y => if built x != built y then built y else
    if weight x != weight y then weight x > weight y else toString (repr x) > toString (repr y)
  let first := if better a b then forth else back
  let second := if better a b then back else forth
  [first,second].find? fun r => !built r.from_ && !occurs r.from_ r.to_

/-- Rewrite until nothing applies, with every step. -/
private def simplify (w : World) (rules : List Rule) (t : Expr) : Expr × List (Rule × Expr × Expr) := Id.run do
  let mut t := t
  let mut steps := []
  for _ in List.range 100 do
    let next := rules.findSome? fun r =>
      let u := replace r.from_ r.to_ 0 t
      if u == t then none else (norm w u).map (r,·)
    let some (r,u) := next | break
    if u == t then break
    steps := steps ++ [(r,t,u)]
    t := u
  return (t,steps)

/-- The type of both sides of an equation. -/
private def about (w : World) : Expr → Option Expr
  | .fam k ix => if k.startsWith "=#" then (w.equalities.find? (·.2 == k)).map (·.1) else
      if isEq k then some (.fam (k.drop 1).toString (ix.take (ix.length-2))) else none
  | _ => none

/-- `r` turns `a` into `b`. From a proof of one of them, a proof of the other.
It is shown for every `z` in the place of `r.to_`, so that only what stood in
`a` is replaced. -/
private def carry (r : Rule) (h : String) (a b : Expr) (forth : Bool) (says : Option (String × String)) : F (Option String) := do
  let w := (← get).w
  let some (p,_) := sides r.ty | return none
  let k ← fresh "by"
  let n ← fresh "h"
  let z ← fresh "z"
  let some whole := quote w (replace r.from_ (.global z) 0 a) | return none
  let some kind := (about w r.ty).bind (quote w) | return none
  let (some x,some y,some from_,some to_) := (quote w a,quote w b,quote w r.from_,quote w r.to_) | return none
  let first := p == r.from_
  let same : Syn := if first then .same {} from_ (name z) else .same {} (name z) from_
  let bare := fun (t : Syn) => Param.mk {} none "" (some t)
  let step : Syn := .lam {} [bare (name z),bare (name "e")] (.rewrite {} (!first) (name "e") (.lam {} [bare (name "x")] (name "x")))
  let ty : Syn := .arrow {} false [.mk {} (some .index) z (some kind),.mk {} none "e" (some same)]
    (if forth then .arrow {} false [bare x] whole else .arrow {} false [bare whole] x)
  line {gives := [n,k,z], uses := [r.name,h], says
        wrap := fun t => .bind {} none (.var {} k) (some ty) step (.bind {} none (.var {} n) (some (if forth then y else x)) (call k [to_,name r.name,name h]) t)}
  return some n

private def spine : Nat → Expr → Option (List Expr × Expr)
  | 0,t => some ([],t)
  | n+1,.pi _ _ a t => (spine n t).map fun (as,r) => (a::as,r)
  | _,_ => none

private def telescope : Expr → List Expr × Expr
  | .pi _ _ a t => let (as,r) := telescope t; (a::as,r)
  | t => ([],t)

private partial def apart : Expr → Expr → Bool
  | .intro _ i xs,.intro _ j ys => i != j || (xs.zip ys).any fun (x,y) => apart x y
  | _,_ => false

/-- The rows of a family whose results can meet these indices. -/
private def rowsAt (w : World) (k : String) (ix : List Expr) : Option (List Nat) := do
  let (_,f) ← w.env.families.lookup k
  return f.rows.zipIdx.filterMap fun (r,j) => if (r.result.zip ix).any fun (a,b) => apart a b then none else some j

private def equation (t a b : Expr) : F (Option Expr) := do
  match (eqType t a b).run (← get).w with
  | .ok (e,w) => modify fun s => {s with w}; return some e
  | .error _ => return none

private def addValue (v : Value) : F Unit := modify fun s =>
  if s.pool.any fun u => u.term == v.term && u.ty == v.ty then s else {s with pool := s.pool ++ [v]}

private def finish (t : Syn) (uses : List String) : F Unit := modify fun s => if s.done.isSome then s else {s with done := some (t,uses)}

/-- A value is no part of itself. From `n : p == C(…, p, …)`, or `S(S(p))` and
the like, a proof of `Never` by induction on `p`. -/
private def endless (n : String) (goal : Expr) : F (Option Syn) := do
  let some (a,b) := sides goal | return none
  let (p,whole,first) := if built a then (b,a,false) else (a,b,true)
  let .intro d j xs := whole | return none
  let w := (← get).w
  let some at_ := xs.findIdx? (occurs p) | return none
  let some (_,f) := w.env.families.lookup d | return none
  let some i := w.insts.find? fun i => i.family == d && i.ctors.any (·.2 == j) | return none
  let some row := f.rows[j]? | return none
  let types := row.fields.map fun f => (f.binding d).ty
  if types.any (anyVar fun _ => true) || types[at_]? != some (.fam d i.sort) then return none
  let some kinds := types.mapM (quote w) | return none
  let some kind := quote w (.fam d i.sort) | return none
  -- `p` below one constructor, or below several with one field.
  let rec deep : Expr → Nat → Option Nat
    | t,k => if t == p then some k else match t with
      | .intro e l [x] => if e == d && l == j then deep x (k+1) else none
      | _ => none
  let some depth := (if xs[at_]? == some p then some 1 else if xs.length == 1 then deep whole 0 else none) | return none
  let others := (List.range xs.length).filter (· != at_)
  let c := w.ctorName d j
  let wrap := fun (x : Syn) (ys : Nat → Syn) => (List.range depth).foldl (fun x _ => call c ((List.range xs.length).map fun q => if q == at_ then x else ys q)) x
  let some given := others.mapM fun q => (xs[q]?).bind (quote w) | return none
  let some mine := quote w p | return none
  let law ← fresh "endless"
  let var := fun (x : String) (q : Nat) => name s!"{x}{q}"
  let big := wrap (name "x") (var "a")
  let arms := i.ctors.filterMap fun (c',l) => do
    let r ← f.rows[l]?
    let vs := (List.range r.fields.length).map fun q => s!"k{q}"
    let pat := Pat.ctor {} c' (vs.map (.var {} ·))
    if l != j then return (pat,call "absurd" [name "e"])
    let es := (List.range xs.length).map fun q => Pat.var {} s!"e{q}"
    let bind := match es.reverse with | [] => Pat.wild {} | e::es => es.foldl (fun acc q => .tuple {} q acc) e
    return (pat,.bind {} none bind none (call "inject" [name "e"]) (call law (var "k" at_ :: others.map (var "k") ++ [var "e" at_])))
  let same : Syn := if first then .same {} (name "x") big else .same {} big (name "x")
  let never := (← get).never
  modify fun s => {s with lemmas := s.lemmas ++ [{
    pos := {}, name := law, law := true, out := some (name never), body := some (.cases {} (name "x") "" arms)
    params := .mk {} none "x" (some kind) :: (others.filterMap fun q => (kinds[q]?).map fun t => .mk {} (some .index) s!"a{q}" (some t)) ++ [.mk {} none "e" (some same)]}]}
  return some (call law (mine :: given ++ [name n]))

/-- The parts of a pair, with a name for each. -/
private partial def opened (t : Expr) : F (List (String × Expr)) := do
  let w := (← get).w
  match t with
  | .sigma _ _ a b =>
    let x ← fresh (if isClaim w a then "h" else "t")
    return (x,a) :: (← opened ((norm w (subst [.global x] b)).getD b))
  | _ => return [(← fresh (if isClaim w t then "h" else "t"),t)]

/-- Take in a proof `n` of `ty`, and draw what follows from it directly. -/
private partial def learn (n : String) (ty : Expr) (label : String := "") : F Unit := do
  let s ← get
  if s.done.isSome || s.left == 0 then return
  -- A step costs more when there is more to compare with.
  set {s with left := s.left - (1 + (s.facts.length + s.pool.length)/20 + weight ty/50)}
  let w := s.w
  let w0 := s.never
  -- What stands inside a pair or a function is taken in on its own.
  let (goal,steps) := if ty matches .pi .. | .sigma .. then (ty,[]) else simplify w s.rules ty
  let key := toString (repr goal)
  if s.known.contains key then return
  if let some (a,b) := sides goal then if a == b then return
  let mut n := n
  for ((r,a,b),i) in steps.zipIdx do
    let some m ← carry r n a b true (if i+1 == steps.length then some (w.print [] b,"") else none) | return
    n := m
  modify fun s => {s with known := s.known.insert key}
  match goal with
  | .pi .. =>
    let (params,out) := telescope goal
    modify fun s => {s with makers := s.makers ++ [{key := "", law := true, params, out, value := fun _ => .global n, name := n}]}
  | .sigma .. =>
    let parts ← opened goal
    let some ((last,_),front) := (parts.getLast?).map (·,parts.dropLast) | return
    let pat := front.foldr (fun (x,_) acc => Pat.tuple {} (.var {} x) acc) (.var {} last)
    let (claims,terms) := parts.partition fun (_,c) => isClaim w c
    let some_ := if terms.isEmpty then "" else " for some " ++ ", ".intercalate (terms.map fun (x,c) => s!"{x}: {w.print [] c}")
    line {gives := parts.map (·.1), uses := [n], wrap := .bind {} none pat none (name n)
          says := some (", ".intercalate (claims.map fun (_,c) => w.print [] c) ++ some_,label)}
    for (x,c) in terms do addValue ⟨c,.global x,1⟩
    for (x,c) in claims do learn x c
  | .fam k ix =>
    match clashing goal with
    | some ((_,i,xs),(_,j,ys)) =>
      if i != j then return ← finish (call "absurd" [name n]) [n]
      let parts ← (xs.zip ys).mapM fun (a,b) => return (← fresh "h",a,b)
      let some (_,f) := (match xs with | [] => none | _ => (sides goal).bind fun (a,_) => match a with | .intro d _ _ => w.env.families.lookup d | _ => none) | return
      let some row := f.rows[i]? | return
      let d := match sides goal with | some (.intro d _ _,_) => d | _ => ""
      -- Only fields whose types do not depend on the others.
      let types := row.fields.map fun f => (f.binding d).ty
      if types.any (anyVar fun _ => true) then return
      let mut found := []
      for ((x,a,b),t) in parts.zip types do
        let some e ← equation t a b | return
        found := found ++ [(x,e,a,b)]
      let pat := match (parts.map fun (x,_) => Pat.var {} x).reverse with
        | [] => Pat.wild {}
        | p::ps => ps.foldl (fun acc q => .tuple {} q acc) p
      let text := ", ".intercalate (found.filterMap fun (_,e,a,b) => if a == b then none else some (w.print [] e))
      line {gives := parts.map (·.1), uses := [n], wrap := .bind {} none pat none (call "inject" [name n])
            says := some (text,"")}
      for (x,e,_,_) in found do learn x e
    | none =>
      if (sides goal).isSome then
        let some r := oriented ⟨n,goal⟩ |
          if let some t ← endless n goal then
            let m ← fresh "h"
            line {gives := [m], uses := [n], wrap := .bind {} none (.var {} m) (some (name w0)) t
                  says := some ("impossible: no value is a part of itself","by induction")}
            return ← finish (name m) [m]
          modify fun s => {s with facts := s.facts ++ [⟨n,goal⟩]}
          return
        -- What this equation changes is taken in again.
        let old := (← get).facts
        let (stale,kept) := old.partition fun f => occurs r.from_ f.ty
        modify fun s => {s with
          rules := s.rules.filter (fun q => !stale.any (·.name == q.name)) ++ [r]
          facts := kept ++ [⟨n,goal⟩]
          pool := s.pool.foldl (fun out v =>
            let t := (simplify w [r] v.term).1
            if out.any fun u : Value => u.term == t && u.ty == v.ty then out else out ++ [{v with term := t, size := if t == v.term then v.size else min v.size (weight t)}]) []}
        for f in stale do learn f.name f.ty
      else
        let i := w.instOf k ix
        if i.any (·.opaque_) then
          modify fun s => {s with facts := s.facts ++ [⟨n,goal⟩]}
        else
          if (rowsAt w k ix).any (·.isEmpty) && i.any (fun i => s.mods.contains i.owner) then
            let m ← fresh "h"
            line {gives := [m], uses := [n], wrap := .bind {} none (.var {} m) (some (name w0)) (.cases {} (name n) "" [])
                  says := some (s!"impossible: no constructor of {(i.map fun i => i.ref.show false).getD k} gives this","")}
            return ← finish (name m) [m]
          modify fun s => {s with facts := s.facts ++ [⟨n,goal⟩]}
  | _ => return

/-- Ways to give arguments: for each parameter its value, and how it is written. -/
private def arguments (s : St) (k : Maker) (size : Nat) : List (List Expr) := Id.run do
  let n := k.params.length
  -- By position. Proofs first: their types say what the other arguments are.
  let mut rows : List (List (Nat × Expr)) := [[]]
  for (a,i) in k.params.zipIdx do
    if let .fam f _ := a then
      if !isEq f && isClaim s.w a then
        rows := (rows.flatMap fun row =>
          let mine := s.facts.filterMap fun g => do
            let found ← matchShape i 0 a g.ty (row.filterMap fun (j,t) => if j < i then some (i-1-j,t) else none)
            return (i,Expr.global g.name) :: (found.map fun (j,t) => (i-1-j,t)) ++ row.filter (·.1 > i)
          if mine.isEmpty then [row] else mine).take 60
      -- An equation that is known may say what the arguments are. It need not be the one that is asked for.
      else if let some (x,y) := sides a then
        rows := (rows.flatMap fun row => (s.facts.flatMap fun g => match sides g.ty with
          | none => []
          | some (u,v) => [(u,v),(v,u)].filterMap fun (u,v) => do
            let .fam h _ := g.ty | none
            guard (f == h)
            let start := row.filterMap fun (j,t) => if j < i then some (i-1-j,t) else none
            let found ← matchShape i 0 y v (← matchShape i 0 x u start)
            return found.map (fun (j,t) => (i-1-j,t)) ++ row.filter (·.1 ≥ i)) ++ [row]).take 60
  for (a,i) in k.params.zipIdx do
    rows := (rows.flatMap fun row =>
      if (List.lookup i row).isSome then [row] else
      match (List.range i).reverse.mapM (fun j => List.lookup j row) >>= fun xs => norm s.w (subst xs a) with
      | none => []
      | some t =>
        if isClaim s.w t then
          -- Left for `apply`, which may have to rewrite first.
          [(i,Expr.univ 0)::row]
        else (s.pool.filter fun v => v.ty == t && v.size ≤ size).map fun v => (i,v.term)::row).take 250
  return rows.filterMap fun row => (List.range n).mapM fun j => List.lookup j row

/-- A proof of `t`, from what is known. -/
private def supply (t : Expr) : F (Option Syn) := do
  let s ← get
  let (goal,steps) := simplify s.w s.rules t
  let start : Option (Syn × List String) := match sides goal with
    | some (a,b) => if a == b then some (name "refl",[]) else none
    | none => (s.facts.find? (·.ty == goal)).map fun f => (name f.name,[f.name])
  let some (e,uses) := start | return none
  if steps.isEmpty then return some e
  let some ty := quote s.w goal | return none
  let mut n ← fresh "h"
  line {gives := [n], uses, wrap := .bind {} none (.var {} n) (some ty) e}
  for (r,a,b) in steps.reverse do
    let some m ← carry r n a b false none | return none
    n := m
  return some (name n)

/-- Use a law or a hypothesis at these arguments. -/
private def apply (k : Maker) (xs : List Expr) : F Unit := do
  let s ← get
  if s.done.isSome || s.left == 0 then return
  let site := k.name ++ toString (repr xs)
  if s.tried.contains site then return
  modify fun s => {s with left := s.left-1}
  let some out := norm s.w (subst xs.reverse k.out) | return
  -- Not worth a line when it is known already.
  let (goal,_) := if out matches .pi .. | .sigma .. then (out,[]) else simplify s.w s.rules out
  if s.known.contains (toString (repr goal)) then return
  if let some (a,b) := sides goal then if a == b then return
  let mut args := []
  let mut uses := if k.key == "" then [k.name] else []
  for (x,i) in xs.zipIdx do
    let some a := k.params[i]? | return
    if let .univ _ := x then
      let some t := norm s.w (subst (xs.take i).reverse a) | return
      let some e ← supply t | return
      args := args ++ [e]
      uses := uses ++ (e.refs []).filter (· != "refl")
    else
      let some e := quote s.w x | return
      args := args ++ [e]
      uses := uses ++ e.refs []
  let ty := quote s.w out
  modify fun s => {s with tried := s.tried.insert site}
  let n ← fresh "h"
  let shown := (xs.zip args).filterMap fun (x,a) => if x matches .univ _ || s.facts.any (fun f => x == .global f.name) then none else some (a.text)
  let label := if k.key == "" then "" else k.name ++ (if shown.isEmpty then "" else "(" ++ ", ".intercalate shown ++ ")")
  line {gives := [n], uses, laws := if k.key == "" then [] else [k.key], wrap := .bind {} none (.var {} n) ty (call k.name args)
        says := if out matches .sigma .. then none else some (s.w.print [] out,label)}
  learn n out label

/-- Everything that arguments up to this size give. -/
private def round (size : Nat) : F Unit := do
  for _ in List.range 4 do
    let s ← get
    if s.done.isSome || s.left == 0 then return
    for k in s.makers do
      unless k.law || (← get).pool.length ≥ 120 do
        for xs in arguments (← get) k (size-1) do
          let s ← get
          let t := k.value xs
          if xs.any (· matches .univ _) then continue
          -- A constructor counts once however many fields it has, so that every value of a small type comes early.
          let sizes := xs.map fun x => ((s.pool.find? (·.term == x)).map (·.size)).getD 1
          if (if built t then 1 + sizes.foldl max 0 else sizes.sum + 1) > size then continue
          if let (some t,some a) := (norm s.w t,norm s.w (subst xs.reverse k.out)) then
            let t := (simplify s.w s.rules t).1
            if !isClaim s.w a && s.pool.length < 120 then addValue ⟨a,t,size⟩
    for k in (← get).makers do
      if k.law then
        for xs in arguments (← get) k size do apply k xs
    if (← get).facts.length == s.facts.length && (← get).makers.length == s.makers.length && (← get).pool.length == s.pool.length then return

/-- The lines that lead to the end, and what they take from outside. -/
private def closed (lines : List Line) (t : Syn) (uses : List String) : Syn × List String × List String × List Said :=
  lines.reverse.foldl (fun (t,uses,laws,says) l =>
    if l.gives.any uses.contains then
      (l.wrap t,(uses.filter (!l.gives.contains ·) ++ l.uses).eraseDups,(l.laws ++ laws).eraseDups,
        ⟨l.gives,l.uses,l.says,0⟩::says)
    else (t,uses,laws,says)) (t,uses,[],[])

structure Proof where
  body : Syn
  uses : List String
  laws : List String
  lemmas : List FnDecl
  says : List Said

/-- Values that are not known, of types with known constructors. -/
private def unknowns (s : St) : List (Value × Inst) :=
  let found := s.pool.filterMap fun v => do
    guard !(built v.term)
    let .fam k ix := v.ty | none
    let i ← s.w.instOf k ix
    guard (!i.opaque_ && s.mods.contains i.owner && !i.ctors.isEmpty)
    guard (s.facts.any fun f => occurs v.term f.ty)
    return (v,i)
  let deep := fun (i : Inst) => ((s.w.env.families.lookup i.family).map fun (_,f) => f.rows.any fun r => !r.fields.isEmpty).getD true
  found.mergeSort fun (a,i) (b,j) => if deep i != deep j then deep j else
    if weight a.term != weight b.term then weight a.term < weight b.term else i.ctors.length ≤ j.ctors.length

private partial def search (splits size : Nat) (s : St) : Option Proof × St := Id.run do
  let mut s := s
  for n in List.range' 1 size do
    s := ((round n).run s).2
    if s.done.isSome then break
  if let some (t,uses) := s.done then
    let (body,uses,laws,says) := closed s.lines t uses
    return (some ⟨body,uses,laws,s.lemmas,says⟩,s)
  if splits == 0 || s.left == 0 then return (none,s)
  for (v,i) in (unknowns s).take 3 do
    let some about := quote s.w v.term | continue
    let some (_,f) := s.w.env.families.lookup i.family | continue
    let mut arms := []
    let mut uses := about.refs []
    let mut laws := []
    let mut says := []
    let mut whole := true
    let mut early : Option Proof := none
    for (c,j) in i.ctors do
      let some row := f.rows[j]? | whole := false; break
      let (e,s1) := (fresh "h").run s
      let (xs,s1) := ((row.fields.mapM fun _ => fresh "t") : F _).run s1
      let term := Expr.intro i.family j (xs.map .global)
      let (ty,s1) := (equation v.ty v.term term).run s1
      let some ty := ty | whole := false; break
      let start : F Unit := do
        for (x,q) in xs.zip row.fields do
          let k := (q.binding i.family).ty
          if !anyVar (fun _ => true) k then addValue ⟨k,.global x,1⟩
        learn e ty
      let s1 := (start.run {s1 with lines := []}).2
      let (found,after) := search (splits-1) size s1
      s := {s with next := after.next, left := after.left, lemmas := after.lemmas}
      let some p := found | whole := false; break
      if !(e::xs).any p.uses.contains then early := some p; break
      arms := arms ++ [(Pat.ctor {} c (xs.map (.var {} ·)),e,p.body)]
      uses := uses ++ p.uses.filter (!(e::xs).contains ·)
      laws := laws ++ p.laws
      says := says ++ ⟨[e],[],some (s.w.print [] ty,"case"),1⟩ :: p.says.map fun l => {l with depth := l.depth+1}
    if let some p := early then
      let (body,outer,more,lines) := closed s.lines p.body p.uses
      return (some ⟨body,outer,(more ++ p.laws).eraseDups,s.lemmas,lines ++ p.says⟩,s)
    if whole then
      let s1 := s
      let some kind := quote s.w v.ty | continue
      -- For every value that equals it, so that nothing else is touched.
      let (g,s1) := (fresh "go").run s1
      let body : Syn := .bind {} none (.var {} g)
        (some (.arrow {} false [.mk {} (some .index) "x" (some kind)] (.arrow {} false [.mk {} none "" (some (.same {} about (name "x")))] (name s.never))))
        (.lam {} [.mk {} none "" (some (name "x"))] (.cases {} (name "x") "" (arms.map fun (p,x,b) => (p,.lam {} [.mk {} none "" (some (name x))] b))))
        (call g [about,name "refl"])
      let (body,outer,more,lines) := closed s1.lines body uses
      return (some ⟨body,outer,(more ++ laws).eraseDups,s1.lemmas,lines ++ says⟩,s1)
  return (none,s)

/-- What `Γ` has, seen from the module `m`. Laws outside `allowed` are left out. -/
def start (w : World) (all : List Module) (m : Module) (never : String) (allowed : String → Bool) (left : Nat) : St := Id.run do
  let mut makers := []
  for (k,e) in w.fns do
    let .done f := e.state | continue
    let base := (k.splitOn "[").head!
    unless f.key == k && declares all m (short k) == some base && !(e.decl.body.any Syn.open_) do continue
    if f.law && !allowed base then continue
    -- A defined function computes; only the unknown ones make new terms.
    if !f.law && e.decl.body.isSome then continue
    let some ty := norm w f.ty | continue
    let some (params,out) := spine f.names.length ty | continue
    makers := makers ++ [({key := if f.law then base else "", law := f.law, params, out, name := short base
                           value := fun xs => xs.foldl .app (.global k)} : Maker)]
  for i in w.insts do
    if i.opaque_ || !(visible all m).contains i.owner || isEq i.family then continue
    let some (_,f) := w.env.families.lookup i.family | continue
    for (c,j) in i.ctors do
      let some row := f.rows[j]? | continue
      makers := makers ++ [{key := "", law := false, params := row.fields.map fun f => (f.binding i.family).ty
                            out := .fam i.family row.result, name := c, value := .intro i.family j}]
  return {w, mods := visible all m, taken := all.flatMap fun m => m.items.flatMap fun i => i.name :: i.refs, never, makers, left}

/-- Use the laws as equations from left to right, as far as that goes. -/
private def evaluate (s : St) (t : Expr) : Expr := Id.run do
  let laws := s.makers.filterMap fun k => if !k.law then none else (sides k.out).bind fun (a,b) =>
    if built a || a matches .var _ then none else some (k.params.length,a,b)
  let mut t := t
  for _ in List.range 60 do
    let parts := subterms t
    let next := laws.findSome? fun (n,a,b) => parts.findSome? fun u => do
      let found ← matchShape n 0 a u []
      let xs ← (List.range n).mapM fun i => List.lookup i found
      let v ← norm s.w (replace u (subst xs b) 0 t)
      if v == t then none else some v
    let some u := next | break
    t := u
  return t

/-- An equation about an unknown value `p` may be false for every value there
could be, which takes a law `u(x) == d` for all `x` to say. Propose the laws
that hold for small `x`. -/
def guesses (s : St) : List (Syn × Syn) := Id.run do
  let mut out := []
  for f in s.facts do
    let some (u,c) := (sides f.ty).map fun (a,b) => if built a then (b,a) else (a,b) | continue
    unless built c do continue
    for (v,i) in unknowns s do
      -- Few values can only speak for a type with few constructors.
      if out.length ≥ 5 || i.ctors.length > 4 || !occurs v.term u || occurs v.term c then continue
      let xs := (valuesOf s.w.env 5 v.ty).take 5
      let some d := (xs.head?).map fun x => evaluate s (replace v.term x 0 u) | continue
      if apart d c && xs.all fun x => evaluate s (replace v.term x 0 u) == d then
        let .fam k ix := f.ty | continue
        let law := Expr.fam k (ix.take (ix.length-2) ++ [replace v.term (.global "x") 0 u,d])
        if let (some t,some e) := (quote s.w v.ty,quote s.w law) then
          out := out ++ [(t,e)]
  return out

/-- The names of a proof, counted from one in the order in which they come. -/
def tidy (p : Proof) (taken : List String) : Proof := Id.run do
  let stem := fun (x : String) => (x.toList.reverse.dropWhile Char.isDigit).reverse |> String.ofList
  let mut to : List (String × String) := []
  for x in (p.says.flatMap (·.gives)).eraseDups do
    let s := stem x
    let n := (to.filter fun (y,_) => stem y == s).length
    let some n := (List.range' (n+1) 1000).find? fun n => !taken.contains s!"{s}{n}" && !to.any (·.2 == s!"{s}{n}") | continue
    to := to ++ [(x,s!"{s}{n}")]
  let one := fun x => (to.lookup x).getD x
  let text := fun (t : String) => Id.run do
    let mut out := ""
    let mut word := ""
    for c in t.toList do
      if c.isAlphanum || c == '_' || c == '\'' then word := word.push c else
        out := (out ++ one word).push c
        word := ""
    return out ++ one word
  return {p with
    body := p.body.map one .hole
    says := p.says.map fun l => {l with gives := l.gives.map one, uses := l.uses.map one, says := l.says.map fun (a,b) => (text a,text b)}}

end Conflict

/-- A proof that a Spec contradicts itself, checked like any other. -/
structure Contradiction where
  /-- The module with the proof stands last. -/
  program : List Module
  checked : CheckedWorld build program
  /-- Evidence taken from a definition in the checked kernel, including index laws. -/
  refuted : checked.world.env.kernel.ProvesEmpty
  /-- The laws it uses, by module. -/
  laws : List String
  says : List Conflict.Said

/-- No implementation can be linked with the checked part to obtain a closed world. -/
theorem Contradiction.noCompletion (c : Contradiction) :
    ¬ ∃ (i : World) (l : Linking), linkAll c.checked.world i = .ok l ∧
      OneContext.Whole l.out.env.kernel.module.items := by
  rintro ⟨_,_,linked,whole⟩
  exact linkAllConflict c.refuted linked whole

#print axioms Contradiction.noCompletion

/-- A name that means nothing yet. -/
private def unused (all : List Module) (x : String) : String :=
  let words := all.flatMap fun m => m.name :: m.items.flatMap fun
    | .data d => d.name :: (d.ctors.getD []).map (·.name) ++ d.tparams
    | i => [i.name]
  ((x :: (List.range' 1 1000).map fun n => s!"{x}{n}").find? (!words.contains ·)).getD x

/-- Look for a contradiction among what `all` leaves open. `size` bounds the
terms that laws are used at, `splits` the cases inside each other, and `left`
the steps. -/
def contradiction (all : List Module) (splits : Nat := 3) (size : Nat := 3) (left : Nat := 4000) : Err (Option Contradiction) := do
  let specs := all.filter fun m => m.items.any isHole
  if (openHoles all).isEmpty then return none
  let never := unused all "Never"
  let no := unused all "no"
  let lemma_ := unused all "always"
  -- The question as a module: the Specs, and `no : Never` to be proved.
  let title := unused all "Contradiction"
  let asking := fun (more : List FnDecl) (body : Syn) =>
    let goal : FnDecl := {pos := {}, name := no, law := true, out := some (.name {} never []), body := some body}
    let empty : DataDecl := {pos := {}, name := never, info := true, ctors := some []}
    let items := specs.map (fun m => Item.use {} m.name) ++ [Item.data empty] ++ more.map Item.fn ++ [Item.fn goal]
    ({pos := {}, role := .library, name := title, items} : Module)
  let open_ : Syn := .hole {file := "search"} "no"
  let search := fun (more : List FnDecl) (n left : Nat) (allowed : String → Bool) => do
    let ask := asking more open_
    let b ← build (all ++ [ask])
    return Conflict.search n size (Conflict.start (withGeneric b.world (all ++ [ask]) ask) (all ++ [ask]) ask never allowed left)
  let mut more : List FnDecl := []
  let mut answer := none
  -- One budget for all of it.
  let mut rest := left
  for n in List.range (splits+1) do
    let (found,s) ← search more n rest fun _ => true
    answer := found.map (·,n,rest-s.left)
    rest := s.left
    if answer.isSome || rest == 0 then break
    if n == 0 then
      -- Every look checks the whole program again.
      let mut looks := 80000 / (400 + (all.map fun m => m.text.length).sum)
      for (t,e) in Conflict.guesses s do
        let law : FnDecl := {pos := {file := "search", line := 1}, name := lemma_, law := true, params := [.mk {} none "x" (some t)], out := some e, body := some (.hole {file := "search", line := 1} "always")}
        for k in [0,1,2] do
          if more.isEmpty then
            let (done,plan) := (prove (all ++ [asking [law] open_]) "always" 20 k []).run {left := min 25 looks}
            looks := looks - (min 25 looks - plan.left)
            if let some done := done then
              more := (done.flatMap (·.items)).filterMap fun | .fn d => if d.name == lemma_ then some d else none | _ => none
      if !more.isEmpty then
        let (found,s) ← search more 0 rest fun _ => true
        answer := found.map (·,0,rest-s.left)
        rest := s.left
        if answer.isSome then break
  let some (p,n,steps) := answer | return none
  -- Leave out one law after another, for as long as the rest still contradict.
  let mut p := p
  for l in p.laws do
    if p.laws.length > 1 && p.laws.contains l then
      let kept := p.laws
      for m in List.range' n (splits+1-n) do
        if p.laws.contains l then
          if let some q := (← search more m (2*steps+100) fun k => kept.contains k && k != l).1 then p := q
  p := Conflict.tidy p (all.flatMap fun m => m.items.flatMap fun i => i.name :: i.refs)
  let used := p.body.refs []
  more := more.filter fun d => used.contains d.name
  let ask := asking (more ++ p.lemmas.filter fun d => used.contains d.name) p.body
  let program := (← (all ++ [ask]).mapM fun m => parse m.name m.text).flatten
  -- What is not accepted is no answer.
  let checked ← match certify build program with | .ok c => pure (release c) | .error _ => return none
  -- Recover the typed witness independently of how the search built the source.
  let some ⟨refuted⟩ := checked.world.env.kernel.emptyLaw? (title ++ "." ++ no) | return none
  let base := (more.flatMap fun d => (d.body.map (Syn.refs [])).getD []).filterMap fun x => do
    let k ← declares (all ++ [ask]) ask x
    guard (all.any fun m => m.items.any fun | .fn d => d.law && m.name ++ "." ++ d.name == k | _ => false)
    return k
  let names := ", ".intercalate (base.eraseDups.map short)
  let front := more.map fun d => (⟨[],[],some ("for every x: " ++ (d.out.map Syn.text |>.getD ""),s!"{d.name}, by induction from {names}"),0⟩ : Conflict.Said)
  return some {program, checked, refuted, laws := (p.laws.filter fun l => !l.startsWith (ask.name ++ ".")) ++ base, says := front ++ p.says}

/-- The proof for people. A line is numbered when it says something, and names
the lines it comes from. -/
def Contradiction.show (c : Contradiction) : String :=
  let shown := c.says.filter (·.says.isSome)
  let rec reasons : Nat → String → List Nat
    | 0,_ => []
    | n+1,x => match shown.findIdx? (·.gives.contains x) with
      | some i => [i+1]
      | none => (c.says.filter (·.gives.contains x)).flatMap fun l => l.uses.flatMap (reasons n)
  let line := fun ((l : Conflict.Said),i) => match l.says with
    | none => ""
    | some (a,law) =>
      let from_ := ((l.uses.flatMap (reasons c.says.length)).eraseDups.mergeSort).map toString
      let why := (if law == "" then [] else [law]) ++ (if from_.isEmpty then [] else ["from " ++ ", ".intercalate from_])
      s!"{"".pushn ' ' (2*l.depth+2)}{i+1}. {a}    ({", ".intercalate why})"
  let laws := c.program.flatMap fun m => m.items.map fun i => m.name ++ "." ++ i.name
  s!"contradiction: nothing can satisfy {", ".intercalate (laws.filter c.laws.contains)}" ++ (if c.laws.eraseDups.length > 1 then " together" else "") ++ "\n" ++
    "\n".intercalate (shown.zipIdx.map line)

end Surface
