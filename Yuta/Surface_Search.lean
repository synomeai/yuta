import Yuta.Surface_Guess
import Yuta.Surface_Exchange
import Yuta.Surface_Sample

/-! Looking for terms that fill holes. A Spec whose holes nobody filled and a
`?name` in a body are the same problem, `Γ ⊢ ?m : A`, so one search serves
both, and also the laws that a comparison of two Specs asks for. The search
only proposes source text. Whether a proposal is right is decided by `certify`,
which knows nothing about how it was found. -/
namespace Surface
open Yuta.Term Yuta.Term.Expr

structure Plan where
  /-- How a program is checked: with hidden contents, or all at once. -/
  look : List Spec → Err World := build
  /-- Programs that may still be checked. -/
  left : Nat := 3000
  /-- With a length, a longer program counts for more than one: what a long
  proof costs to check grows faster than its text. -/
  length : Nat := 0
  next : Nat := 0

abbrev S := StateM Plan

private def textLength (all : List Spec) : Nat := (all.map (·.text.length)).sum

private def look (all : List Spec) : S (Option World) := do
  let p ← get
  if p.left == 0 then return none
  let times := if p.length == 0 then 1 else max 1 (textLength all / p.length)
  set {p with left := p.left - times*times}
  return (p.look all).toOption

/-- A colon cannot occur in a parsed hole name. Temporary holes disappear
before printing a candidate. Keep the separate roles disjoint as well. -/
private def temporary (role key : String) := ":" ++ role ++ ":" ++ key

/-- A new hole, at a position that no other hole has. -/
private def blank : S (String × Syn) := do
  let p ← get
  set {p with next := p.next+1}
  let x := temporary "step" (toString p.next)
  return (x,.hole {file := "search", line := 0, col := p.next} x)

def plug (x : String) (t : Syn) (all : List Spec) : List Spec :=
  all.map fun m => {m with items := m.items.map (·.map id fun p y => if y == x then t else .hole p y)}

private def holeName (h : Hole) : String := (((short h.key).drop 1).takeWhile (· != '#')).toString

private def wanted (b : World) (x : String) : Option Hole :=
  b.holes.find? fun h => (h.kind matches .wanted) && holeName h == x


/-- The module and the declaration in which a hole is written. -/
private def siteOf (all : List Spec) (x : String) : Option (Spec × FnDecl) :=
  all.findSome? fun m => m.items.findSome? fun
    | .fn d => if (d.body.map (has x)).getD false then some (m,d) else none
    | _ => none
where
  has (x : String) (t : Syn) : Bool := (t.map id fun p y => if y == x then .name p "?" [] else .hole p y).refs [] |>.contains "?"

/-- A term over `Γ` with every call written out. -/
private def spelled (h : Hole) (t : Expr) : Option Expr :=
  (compute (h.calls.foldl (fun t (x,call) => replace x call 0 t) t)).toOption

/-- The names of `Γ`, with their types. -/
private def locals (h : Hole) : List (String × Expr) :=
  h.names.zipIdx.filterMap fun (x,i) => do
    guard (h.mine.contains x && h.names.idxOf x == i)
    return (x,← spelled h (lift (i+1) (← h.ctx[i]?).ty))

/-- Whether `x` has been taken apart already: its value is known here. -/
private def valued (h : Hole) (x : String) : Bool := h.known.get.any fun k => k.head == x && k.value.isSome

/-- Source text for a term, when it can be written in this scope. -/
private def quote (w : World) (h : Hole) (t : Expr) : Option Syn := do
  -- A public call can compute to a private constructor. Recover the call
  -- before printing its arguments, just as World.print folds eliminators.
  let folded := do
    let .intro k j _ := t | none
    let scope ← w.readers
    let owner ← w.insts.find? fun i => i.family == k && i.ctors.any (·.2 == j)
    guard (!scope.contains owner.owner)
    w.defs.findSome? fun (key,body) => do
      let (n,b) := strip 0 body
      let .intro .. := b | none
      let vs ← (Shape.mk key n b []).solve t
      return call (short key) (← vs.mapM fun v => (parseTerm (w.print h.names v)).toOption)
  let e ← folded <|> (parseTerm (w.print h.names t)).toOption
  guard ((e.refs []).all fun x => !h.names.contains x || h.mine.contains x)
  return e
where
  strip (n : Nat) : Expr → Nat × Expr
    | .lam _ _ _ t => strip (n+1) t
    | t => (n,t)

partial def subterms : Expr → List Expr
  | t@(.app a b) => t :: subterms a ++ subterms b
  | t@(.fam _ xs) | t@(.intro _ _ xs) => t :: xs.flatMap subterms
  | t@(.pack _ x y) => t :: subterms x ++ subterms y
  | t@(.elim _ _ _ bs x) => t :: subterms x ++ bs.flatMap subterms
  | t@(.split x _ b) => t :: subterms x ++ subterms b
  | t@(.lam _ _ _ b) => t :: subterms b
  | t => [t]

/-- Variables that a computation in `t` is waiting for. -/
private partial def stuck : Expr → List Nat
  | .elim _ _ _ _ x | .split x _ _ => (match x with | .var i => [i] | _ => []) ++ stuck x
  | .app a b => stuck a ++ stuck b
  | .fam _ xs | .intro _ _ xs => xs.flatMap stuck
  | .pack _ x y => stuck x ++ stuck y
  -- The part before it comes first: the rest is about what that is.
  | .sigma _ _ a t => stuck a ++ (stuck t).filterMap fun i => if i == 0 then none else some (i-1)
  | _ => []

def spine : Nat → Expr → Option (List Expr × Expr)
  | 0,t => some ([],t)
  | n+1,.pi _ _ a t => (spine n t).map fun (as,r) => (a::as,r)
  | _,_ => none

/-- Visible rules for an application. An executable value needs a function,
while evidence may use a law (including an induction hypothesis). -/
private def rulesFor (w : World) (all : List Spec) (m : Spec) (law : Bool) : List (String × FnInfo × Expr) :=
  w.fns.filterMap fun (k,e) => do
    let .done f := e.state | none
    guard (f.law == law && declares all m (short k) == some (k.splitOn "[").head!)
    let (_,p) ← spine f.names.length (← (compute (expand w.defs f.ty)).toOption)
    return (short k,f,p)

/-- Laws with type parameters are checked where they are used. Before a proof
uses them, ask for them at the types that the program mentions. -/
def withGeneric (w : World) (all : List Spec) (m : Spec) : World :=
  let types := (w.fns.flatMap fun (_,e) => e.tps.map (·.2)).foldl (fun ts t => if ts.any (·.show true == t.show true) then ts else ts ++ [t]) []
  let asks := w.fns.flatMap fun (k,e) =>
    if e.decl.law && !e.decl.tparams.isEmpty && e.tps.isEmpty && declares all m (short k) == some k then
      ((e.decl.tparams.foldr (fun _ acc => types.flatMap fun t => acc.map (t :: ·)) [[]]).take 8).map ((k,·)) else []
  asks.foldl (fun w (k,ts) => match (demand {} k ts).run w with | .ok (_,w) => w | .error _ => w) w

/-- Take a variable apart, one new hole for each constructor. -/
private def split (w : World) (all : List Spec) (m : Spec) (x : String) (a : Expr) :
    S (Option (Syn × List String)) := do
  match a with
  | .sigma .. =>
    let n := (← get).next
    let (y,t) ← blank
    return some (.bind {} none (.tuple {} (.var {} s!"a{n}") (.var {} s!"b{n}")) none (name x) t,[y])
  | .fam k ix =>
    let some i := w.instOf k ix | return none
    if i.opaque_ || isEq k || !(visible all m).contains i.owner then return none
    let some (_,f) := w.env.families.lookup k | return none
    let mut arms := []
    let mut new := []
    for (c,j) in i.ctors do
      let some row := f.rows[j]? | return none
      let n := (← get).next
      let (y,t) ← blank
      new := new ++ [y]
      arms := arms ++ [(Pat.ctor {} c ((List.range row.fields.length).map fun q => .var {} s!"v{n}_{q}"),t)]
    return some (.cases {} (name x) "" arms,new)
  | _ => return none

/-- What `x` must be for an equation of `(x: A, t)` to hold: one side is known,
and the other says where `x` stands in it. -/
private partial def witness (t : Expr) : Option Expr := go 0 t
where
  go (k : Nat) : Expr → Option Expr
    | .sigma _ _ a t => go k a <|> go (k+1) t
    | .fam q ix => do
      guard (isEq q)
      let (a,b) := (← ix[ix.length-2]?,← ix.getLast?)
      one k a b <|> one k b a
    | _ => none
  /-- `x` and the parts after it are the last `k+1` variables. -/
  one (k : Nat) (known open_ : Expr) : Option Expr := do
    guard (!anyVar (· ≤ k) known && anyVar (· == k) open_ && !anyVar (· < k) open_)
    let (open_,known) := (lower k 0 open_,lower (k+1) 0 known)
    let v ← place open_ (lift 1 known)
    guard (!anyVar (· == 0) v)
    let v := lower 1 0 v
    guard (subst [v] open_ == known)
    return v
  /-- What stands where the first pattern has its variable. -/
  place : Expr → Expr → Option Expr
    | .var 0,t => some t
    | .intro _ i xs,.intro _ j ys => do guard (i == j); (xs.zip ys).findSome? fun (x,y) => place x y
    | .pack _ a b,.pack _ x y => place a x <|> place b y
    | _,_ => none

/-- Match a law's final premise against local evidence. The indices of that
evidence may determine arguments missing from either side of the equation. -/
private def evidenceEquations (w : World) (h : Hole) (laws : List (String × FnInfo × Expr))
    (vars : List (String × Expr)) : List (Expr × Expr × Syn) :=
  laws.flatMap fun (l,f,p) => Id.run do
    let .fam q ix := p | return []
    unless isEq q && !f.names.isEmpty do return []
    let some (as,_) := spine f.names.length f.ty | return []
    let some a := as.getLast? | return []
    let .ok a := compute (expand w.defs a) | return []
    let n := as.length-1
    return vars.filterMap fun (x,b) => do
      let found ← matchShape n 0 a b []
      let vs ← (List.range n).reverse.mapM fun i => found.lookup i
      let xs ← vs.mapM (quote w h)
      let inst := subst (.var (h.names.idxOf x) :: vs.reverse)
      return (inst (← ix[ix.length-2]?), inst (← ix.getLast?), call l (xs ++ [name x]))

/-- A step that loses nothing when the goal asks for something that exists: split
what has two independent parts, name what an equation determines, and take apart
what has one constructor. -/
private def sureStep (w : World) (all : List Spec) (m : Spec) (h : Hole) (opened : List String) : S (Option (Syn × List String)) := do
  let some goal@(.sigma _ _ _ t) := spelled h h.goal | return none
  if let some v := (witness t).bind (quote w h) then
    let (y,t) ← blank
    return some (.tuple {} (.mk {} none "" (some v)) t,[y])
  if !anyVar (· == 0) t then
    let (x,s) ← blank
    let (y,t) ← blank
    return some (.tuple {} (.mk {} none "" (some s)) t,[x,y])
  let told := evidenceEquations w h (rulesFor w all m true) (locals h)
  if let some (_,_,e) := told.find? fun (v,_,_) => match v with | .var i => anyVar (· == i) goal | _ => false then
    let (y,t) ← blank
    return some (.rewrite {} false e t,[y])
  let single := (locals h).filterMap fun (x,a) => do
    let .fam k ix := a | none
    guard (!isEq k && !opened.contains x && !valued h x && a != goal)
    let i ← w.instOf k ix
    let [(_,j)] := i.ctors | none
    let row ← (← w.env.families.lookup k).2.rows[j]?
    guard (anyVar (· == h.names.idxOf x) goal)
    guard (!row.fields.any fun f => namesFamily k (f.binding k).ty)
    return (x,a)
  for (x,a) in single do
    if let some s ← split w all m x a then return some s
  return none

/-- Functions, laws and constructors are applied by matching their result.
The checker supplies the types of the remaining arguments as new goals.
An inferred argument outside the scope of the hole cannot be printed. -/
private def application (w : World) (h : Hole) (x : String) (n : Nat)
    (known : List (Nat × Expr)) : S (Option (Syn × List String)) := do
  let mut args := []
  let mut holes := []
  for i in (List.range n).reverse do
    if let some v := known.lookup i then
      let some e := quote w h v | return none
      args := e :: args
    else
      let (y,t) ← blank
      args := t :: args
      holes := y :: holes
  return some (call x args.reverse,holes.reverse)

/-- One introduction, application, elimination or rewrite for either kind of hole. -/
private def steps (w : World) (all : List Spec) (m : Spec) (h : Hole) (law : Bool) : S (List (Syn × List String)) := do
  let mut out : List (Syn × List String) := []
  let vars := locals h
  let some goal := spelled h h.goal | return []
  if let .pi _ _ a _ := goal then
    let n := (← get).next
    let (y,t) ← blank
    let x := if a matches .fam .. then s!"e{n}" else s!"f{n}"
    return [(.lam {} [.mk {} none x none] t,[y])]
  let equation := match goal with | .fam k _ => isEq k | _ => false
  if equation then out := out ++ [(name "refl",[])]
  let mut pair := []
  if let .sigma .. := goal then
    let (x,s) ← blank
    let (y,t) ← blank
    pair := [(.tuple {} (.mk {} none "" (some s)) t,[x,y])]
    -- A value that the rest is about is guessed last.
    unless dependent goal do out := out ++ pair; pair := []
  -- What is assumed: a contradiction closes the goal, and an equal goal too.
  for (x,a) in vars do
    match a with
    | .fam k ix =>
      if isEq k then
        if let some (.intro _ i _,.intro _ j _) := do return (← ix[ix.length-2]?,← ix.getLast?) then
          if i != j then out := out ++ [(.cases {} (name x) "" [],[])]
      else if let some i := w.instOf k ix then
        if i.ctors.isEmpty && !i.opaque_ then out := out ++ [(.cases {} (name x) "" [],[])]
    | .pi _ _ (.fam k ix) (.fam n _) =>
      -- `x == y -> Never` where both sides agree already.
      if isEq k && ix.length ≥ 2 && ix[ix.length-1]? == ix[ix.length-2]? &&
          (w.env.families.lookup n).any fun (_,f) => f.rows.isEmpty then
        out := out ++ [(.cases {} (.call {} (name x) [name "refl"]) "" [],[])]
    | _ => pure ()
    if a == goal then out := out ++ [(name x,[])]
  let rules := rulesFor w all m (law || equation)
  let args := fun (f : FnInfo) (found : List (Nat × Expr)) => (List.range f.names.length).reverse.mapM fun i =>
    (found.lookup i).bind (quote w h)
  let mut pending := []
  for (x,f,p) in rules do
    let some known := matchShape f.names.length 0 p goal [] | continue
    -- A recursive call must already show which smaller input it uses.
    -- The checker cannot accept a hole in that position.
    if !law && f.key == h.law then
      let some (as,_) := spine f.names.length f.ty | continue
      let rows := as.foldr (fun a acc => ((vars.filter (·.2 == a)).flatMap fun (y,_) =>
        acc.map (name y :: ·)).take 40) [[]]
      unless as.isEmpty do out := out ++ rows.map fun xs => (call x xs,[])
      continue
    let some step ← application w h x f.names.length known | continue
    -- A linear input cannot occur inside an argument that may be copied.
    -- Consume it first, then rebuild the public data from its fields.
    if !law && f.names.length == 1 && step.2.length == 1 then
      if let .pi _ mode a _ := f.ty then
        if mode == reuse then
          for (g,u,r) in rules do
            unless r == a && u.names.length == 1 do continue
            let .pi _ usage b _ := u.ty | continue
            unless usage == lin do continue
            for (v,t) in vars do
              unless t == b do continue
              let some (.cases _ _ _ arms,_) ← split w all m v a | continue
              let some rebuilt := arms.mapM fun (pat,_) => do
                let .ctor _ c _ := pat | none
                return (pat,call x [call c (pat.binds.map name)])
                | continue
              out := out ++ [(.cases {} (call g [name v]) "" rebuilt,[])]
    if step.2.isEmpty then out := out ++ [step]
    else if f.key != h.law then pending := pending ++ [step]
  -- For data, build the value directly before trying functions returning it.
  if law then out := out ++ pending
  let laws := if law || equation then rules else []
  let mut turns : List (Syn × Bool) := []
  for (x,f,p) in laws do
    let .fam k ix := p | continue
    unless isEq k do continue
    for (side,back) in [(ix[ix.length-2]?,false),(ix.getLast?,true)] do
      let some side := side | continue
      if side matches .var _ then continue
      for t in (subterms goal).eraseDups do
        if let some xs := (matchShape f.names.length 0 side t []).bind (args f) then
          turns := turns ++ [(call x xs,back)]
  for (x,a) in vars do
    if let .fam k ix := a then if isEq k then
      for (side,back) in [(ix[ix.length-2]?,false),(ix.getLast?,true)] do
        if side.any fun e => replace e (.univ 0) 0 goal != goal then turns := turns ++ [(name x,back)]
  if equation then
    let parts := subterms goal
    for (a,b,e) in evidenceEquations w h laws vars do
      if a != b && parts.contains a && parts.contains b then turns := turns ++ [(e,false)]
  for back in [false,true] do
    if back then
      -- Before using an equation from right to left, open what blocks the goal.
      let blocked := (stuck goal).eraseDups.filterMap fun i => h.names[i]?
      let inGoal := (subterms goal).filterMap fun | .var i => h.names[i]? | _ => none
      for x in (blocked ++ inGoal ++ vars.map (·.1)).eraseDups do
        if valued h x then continue
        if let some a := vars.lookup x then
          if let some s ← split w all m x a then out := out ++ [s]
    for (e,b) in turns do
      if b == back then
        let (y,t) ← blank
        out := out ++ [(.rewrite {} back e t,[y])]
  -- Constructor indices fix arguments just as a rule conclusion does.
  if let .fam k ix := goal then
    unless equation do
      if let some i := w.instOf k ix then
        if !i.opaque_ && (visible all m).contains i.owner then
          for (c,j) in i.ctors do
            let some row := (w.env.families.lookup k).bind (·.2.rows[j]?) | continue
            -- The indices of the goal fix some of the arguments.
            let n := row.fields.length
            let known := (pairUp row.result ix).bind fun ps =>
              ps.foldlM (fun acc (p,t) => matchShape n 0 p t acc) []
            let some known := known | continue
            let some made ← application w h c n known | continue
            -- A single indexed constructor exposes its premises without
            -- splitting the values in its indices into cases first.
            out := if law && (made.2.isEmpty || (i.ctors.length == 1 && !known.isEmpty))
              then made::out else out ++ [made]
  return out ++ pair ++ (if law then [] else pending)
where
  dependent : Expr → Bool | .sigma _ _ _ t => anyVar (· == 0) t | _ => false

/-- `all` with the proofs of other laws left out. No type depends on them, and
the contents of a hole may be checked while other holes are unknown (UK-H15).
A law that refers back to the one with the hole stays, because the two must
descend together. A Spec is proved over what it uses alone: how that is
filled, it does not see. -/
private def around (m : Spec) (law : String) (all : List Spec) : List Spec :=
  let all := if m.of.isNone then all.filter fun n => (visible all m).contains n.name else all
  let laws := all.flatMap fun m => m.items.filterMap fun | .fn f => if f.law then f.body.map fun b => (f.name,b.refs []) else none | _ => none
  let back := laws.foldl (fun seen _ => laws.foldl (fun seen (y,ys) =>
    if !seen.contains y && ys.any (seen.contains ·) then y::seen else seen) seen) [law]
  all.map fun m => {m with items := m.items.map fun
    | .fn f => if f.law && f.body.isSome && !back.contains f.name then .fn {f with body := some (.hole f.pos (temporary "other" (m.name ++ ":" ++ f.name)))} else .fn f
    | i => i}

/-- Prove what `?x` asks for. Goals seen on the way down are not tried again. -/
partial def prove (all : List Spec) (x : String) (depth splits : Nat) (seen : List Expr) (opened : List String := [])
    (seen_ : Option World := none) : S (Option (List Spec)) := do
  let some (m,d) := siteOf all x | return none
  let some b ← (match seen_ with | some b => pure (some b) | none => look (around m d.name all)) | return none
  let some h := wanted b x | return (if b.holes.any fun h => holeName h == x then none else some all)
  if depth == 0 || seen.contains h.goal then return none
  let w := {withGeneric b.core all m with readers := some (visible all m)}
  let sure ← sureStep w all m h opened
  for ((step,new),i) in (sure.toList ++ (← steps w all m h true)).zipIdx do
    -- One case costs nothing where the goal is about that value.
    let opens := match step with
      | .cases _ _ _ (_::_::_) => 1
      | .cases _ (.name _ y []) _ [_] => if anyVar (· == h.names.idxOf y) h.goal then 0 else 1
      | _ => 0
    -- A variable that was taken apart may stay in scope; once is enough.
    let subject := match step with | .cases _ (.name _ y []) _ _ | .bind _ _ _ _ (.name _ y []) _ | .rewrite _ _ (.name _ y []) _ => [y] | _ => []
    if opens > splits || subject.any opened.contains then continue
    let mut now := plug x step all
    if new.isEmpty then
      if (← look (around m d.name now)).any fun b => !b.holes.any fun h => h.key.startsWith (m.name ++ ".?") && h.pos == step.pos && (h.kind matches .waiting _) then
        return some now
      continue
    let some b ← look (around m d.name now) | continue
    -- A single branch can keep the goal but expose new evidence.
    let prior := if new.length == 1 && !(step matches .cases ..) then h.goal::seen else []
    let mut fresh := some b
    let mut done := true
    for y in new do
      if done then
        match ← prove now y (depth-1) (splits-opens) prior (subject ++ opened) fresh with
        | some next => now := next
        | none => done := false
        fresh := none
    if done then return some now
    if (← get).left == 0 || sure.isSome && i == 0 then return none
  return none

/-! Equations that directly give the rows of a definition. -/

/-- Laws of the form `f(patterns) == result` are the definition of `f`. This
is the reading of a function in `Reread`, the other way around. -/
private def fromLaws (spec : Spec) (impl : Spec) (d : FnDecl) (rest : Syn) : Option Syn := do
  -- An operation that only applies a constructor is read as that constructor.
  let made := impl.items.filterMap fun
    | .fn f => match f.body with
      | some (.name _ c []) => if isUpper c && f.params.isEmpty then some (f.name,c) else none
      | some (.call _ (.name _ c []) xs) =>
        if isUpper c && xs.map Syn.text == f.params.map (·.name) then some (f.name,c) else none
      | _ => none
    | _ => none
  let named := Syn.map (fun x => (made.lookup x).getD x) .hole
  let rows := spec.items.filterMap fun
    | .fn l => if !l.law then none else do
      let mut t ← l.out
      let mut premise := false
      while true do
        if let .arrow _ _ _ u := t then t := u; premise := true else break
      let .same _ a b := t | none
      let xs ← match a with
        | .name _ g [] => if g == d.name then some [] else none
        | .call _ (.name _ g _) xs => if g == d.name then some xs else none
        | _ => none
      return (premise,← xs.mapM (isPattern <| named ·),b)
    | _ => none
  guard !rows.isEmpty
  let rows := rows.filter (!·.1) ++ rows.filter (·.1)
  -- Nothing reaches a row below one that always matches.
  let always := fun (_,ps,_) => ps.all fun | (.var ..) | .wild _ => true | _ => false
  let rows := rows.takeWhile (!always ·) ++ (rows.find? always).toList
  if d.params.isEmpty then return (← rows.head?).2.2
  -- A column that every law leaves open under the parameter's own name needs no match.
  let kept := (List.range d.params.length).filter fun c => rows.any fun (_,ps,_) => match (ps[c]? : Option Pat) with
    | some (.var _ y) => some y != (d.params[c]?).map (·.name)
    | _ => true
  let pack : List Pat → Option Pat := fun ps => match ps.reverse with
    | [] => none
    | p::qs => some (qs.foldl (fun acc q => .tuple {} q acc) p)
  let packed : List Syn → Option Syn := fun ps => match ps.reverse with
    | [] => none
    | p::qs => some (qs.foldl (fun acc q => .tuple {} (.mk {} none "" (some q)) acc) p)
  if kept.isEmpty then return (← rows.head?).2.2
  let arms ← rows.mapM fun (_,ps,b) => do return (← pack (← kept.mapM (ps[·]?)),b)
  let subject ← packed (← kept.mapM fun c => (d.params[c]?).map fun a => name a.name)
  return .cases {} subject "" (arms ++ [(.wild {},rest)])

/-- Fill the holes `xs` in order, functions before laws. Up to `most` ways. -/
private partial def ways (all : List Spec) (fns laws : List String) (most : Nat) (depth : Nat)
    (limits : List (String × Nat × Nat) := []) (checked : Option World := none) : S (List (List Spec)) := do
  match fns with
  | [] =>
    let some b ← (if checked.isSome then pure checked else look all) | return []
    let mine := laws.filterMap fun x => (siteOf all x).map fun (m,d) => m.name ++ "." ++ d.name
    unless (refuted b.core mine.contains).isEmpty do return []
    let mut now := all
    for x in laws do
      let mut found := none
      -- Few case splits first: a proof by induction needs one for each argument it follows.
      for splits in [0,1,2,3,4] do
        if found.isNone then found := ← prove now x 40 splits []
      let some next := found | return []
      now := next
    return if (← look now).isSome then [now] else []
  | x::fns => do
    let some (m,d) := siteOf all x | return []
    -- A Spec sees its imports, even when an implementation of them
    -- occurs earlier in the input. Its local types belong to that world.
    let some b ← (if m.of.isNone && all.length > 1 then look (around m d.name all)
      else if checked.isSome then pure checked else look all) | return []
    let some h := wanted b x | return ← ways all fns laws most depth limits checked
    let mut out := []
    let whole := match d.body with | some (.hole _ y) => y == x | _ => false
    if whole then
      let rest := temporary "rest" x
      if let some t := (all.find? fun n => some n.name == m.of).bind fun s => fromLaws s m d (.hole {file := "search", col := (100000 + d.pos.line)} rest) then
        let now := plug x t all
        if let some b ← look now then
          let now := if (wanted b rest).isSome then now else prune rest now
          out := ← ways now ((if (wanted b rest).isSome then [rest] else []) ++ fns) laws most depth limits
    unless out.isEmpty do return out
    -- Each argument is a new goal. Keep the bounds local to its branch,
    -- so filling one function never spends another function's depth.
    let (left,opens) := (limits.lookup x).getD (depth,2)
    let w := {b.core with readers := some (visible all m)}
    let tries ← match ← sureStep w all m h [] with
      | some t => pure [t]
      | none => do
        let choices ← steps w all m h false
        let (ready,open_) := choices.partition (·.2.isEmpty)
        let (split_,more) := open_.partition fun (e,_) => e matches .cases .. | .bind ..
        pure (ready ++ more ++ split_)
    for (t,new) in tries do
      if out.length ≥ most || (← get).left == 0 then break
      let cases := t matches .cases .. | .bind ..
      if !new.isEmpty && (left ≤ 1 || (cases && opens == 0)) then continue
      let now := plug x t all
      if let some b ← look now then
        if (refuted b.core).isEmpty then
          let more := new.map fun y => (y,left-1,if cases then opens-1 else opens)
          out := out ++ (← ways now (new ++ fns) laws (most - out.length) depth (more ++ limits) (some b))
    return out
where
  /-- Remove a last case that nothing reaches. -/
  prune (x : String) (all : List Spec) : List Spec := all.map fun m => {m with items := m.items.map fun
    | .fn d => .fn {d with body := d.body.map fun
      | .cases p s e arms => .cases p s e (arms.filter fun (_,b) => match b with | .hole _ y => y != x | _ => true)
      | t => t}
    | i => i}

/-- One extension with a hole for everything that a Spec leaves open
and nobody fills. A hidden type is the author's to choose, unless `shape` says
how to guess it. -/
def outline (all : List Spec) (which : Spec → Bool := fun _ => true) (shape : Option Choice := none) : Err (List Spec) := do
  let mut out := []
  for s in all do
    if s.of.isSome || !which s then continue
    let holes := residual all s
    let fillers := all.filter (·.of == some s.name)
    let put := fun (d : FnDecl) => Item.fn {d with
      params := (givenNames (all.flatMap fun m => m.items.map Item.name) d.params).map (.mk d.pos none · none), out := none, body := some (.hole d.pos d.name)}
    let goals := holes.filterMap fun | .fn d => some (put d) | _ => none
    -- A new name has no version number, also where it fills the second version.
    let called := fun (out : List Spec) (x : String) =>
      let used := (all ++ out).map (·.name)
      let x := x ++ original s.name
      (x::(List.range used.length).map fun i => s!"{x}{i+2}").find? (!used.contains ·) |>.getD x
    let mut chosen := []
    if let some t := holes.find? fun | .data _ => true | _ => false then
      match shape with
      | none => fail t.pos s!"choose the type {t.name} in a Spec first"
      | some shape => chosen := choose all {s with items := holes} shape
    let items := chosen ++ goals.filter fun f => !chosen.any (·.name == f.name)
    unless items.isEmpty do
      let via := (fillers.find? fun m => !fillers.any (·.via == some m.name)).map (·.name)
      out := out ++ [{pos := s.pos, name := called out "Found", of := some s.name, via, items}]
  return out

private def named (all : List Spec) : List (String × Bool) :=
  all.flatMap fun m => m.items.flatMap fun
    | .fn d => ((d.body.map holesOf).getD []).map (·,d.law)
    | _ => []
where
  holesOf (t : Syn) : List String :=
    ((t.map id fun p y => .name p ("?" ++ y) []).refs []).filter (·.startsWith "?") |>.map fun x => (x.drop 1).toString

/-- `program` has the modules of `all` in their places, with the same
declarations, and then those of `more`. Only a declaration with a hole may
have another body. -/
def kept (all more program : List Spec) : Bool :=
  let same := fun (m n : Spec) => m.name == n.name && m.of == n.of && m.via == n.via &&
    m.items.length == n.items.length && (m.items.zip n.items).all fun (i,j) =>
      let open_ := !(named [{m with items := [i]}]).isEmpty
      let bare : Item → String := fun | .fn d => (Item.fn (if open_ then {d with body := none} else d)).text | i => i.text
      bare i == bare j
  let given := all ++ more
  program.length == given.length && (given.zip program).all fun (m,n) => same m n

/-- An answer of the search for `all`, with the modules `more` that it added.
How it was found does not matter: both properties were checked on the answer. -/
structure Filled (prepare : Builder) (all : List Spec) where
  more : List Spec
  /-- The program with its holes filled, read back from the text it prints. -/
  program : List Spec
  checked : CheckedWorld prepare program
  /-- What was written is still there. -/
  kept : kept all more program = true

/-- Fill every hole in `all` and `more`. Each answer has been printed, read and
accepted as if someone had written it. -/
def fillHoles (all : List Spec) (more : List Spec := []) (most : Nat := 1) (plan : Plan := {}) (prepare : Builder := build) :
    Err (List (Filled prepare all) × Bool) := do
  let start := all ++ more
  let holes := (named start).eraseDups
  let laws := holes.filterMap fun (x,l) => if l then some x else none
  let fns := holes.filterMap fun (x,l) => if l then none else some x
  let (first,plan) := (ways start fns laws most 3).run plan
  let (found,plan) := if first.isEmpty && !fns.isEmpty && plan.left > 0 then
    (ways start fns laws most 7).run plan else (first,plan)
  -- What is not accepted is no answer.
  let done := found.filterMap fun p => (do
    let program := (← p.mapM fun m => reparse m.name m.text).flatten
    let checked := release (← certify prepare program)
    if kept : kept all more program then return {more, program, checked, kept}
    throw "the search changed what was written" : Err (Filled prepare all)).toOption
  return (done,plan.left == 0)

/-- Fill what the Specs of `all` leave open. Hidden types that nobody chose
are guessed, in one way after another. -/
def fillSpecs (all : List Spec) (most : Nat := 1) (plan : Plan := {}) : List (Filled build all) × Bool := Id.run do
  -- A guess is one of several, and a large program takes longer to check. One
  -- that leaves only proofs to find is worth more.
  let guessed := fun (more : List Spec) =>
    let left := max 20 (150000 / (400 + textLength all))
    let left := if (named more).all (·.2) then 10*left else left
    (more,{plan with left := min plan.left left, length := 600 + textLength all})
  let ways := match outline all with
    | .ok more => [(more,plan)]
    | .error _ => [Choice.seen,.built,.point].filterMap fun shape => (outline all (shape := some shape)).toOption.map guessed
  let mut out := false
  for (more,plan) in ways do
    if let .ok (found@(_::_),short) := fillHoles all more most plan then return (found,short)
    else out := true
  return ([],out)

end Surface
