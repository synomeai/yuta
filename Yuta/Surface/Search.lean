import Yuta.Surface.Versions
import Yuta.Surface.Sample

/-! Looking for terms that fill holes. A Spec whose holes nobody filled and a
`?name` in a body are the same problem, `Γ ⊢ ?m : A`, so one search serves
both, and also the laws that a comparison of two Specs asks for. The search
only proposes source text. Whether a proposal is right is decided by `certify`,
which knows nothing about how it was found. -/
namespace Surface
open UK2 UK2.Expr

structure Plan where
  /-- How a program is checked: with hidden contents, or all at once. -/
  look : List Module → Err Built := build
  /-- Programs that may still be checked. -/
  left : Nat := 3000
  /-- With a length, a longer program counts for more than one: what a long
  proof costs to check grows faster than its text. -/
  length : Nat := 0
  next : Nat := 0

abbrev S := StateM Plan

private def textLength (all : List Module) : Nat := (all.map (·.text.length)).sum

private def look (all : List Module) : S (Option Built) := do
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

def plug (x : String) (t : Syn) (all : List Module) : List Module :=
  all.map fun m => {m with items := m.items.map (·.map id fun p y => if y == x then t else .hole p y)}

private def holeName (h : Hole) : String := (((short h.key).drop 1).takeWhile (· != '#')).toString

private def wanted (b : Built) (x : String) : Option Hole :=
  b.owed.find? fun h => (h.kind matches .wanted) && holeName h == x

private def name (x : String) : Syn := .name {} x []
private def call (x : String) (xs : List Syn) : Syn := if xs.isEmpty then name x else .call {} (name x) xs

/-- The module and the declaration in which a hole is written. -/
private def siteOf (all : List Module) (x : String) : Option (Module × FnDecl) :=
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

/-- Source text for a term, when it can be written in this scope. -/
private def quote (w : World) (h : Hole) (t : Expr) : Option Syn := do
  let e ← (parseTerm (w.print h.names t)).toOption
  guard ((e.refs []).all fun x => !h.names.contains x || h.mine.contains x)
  return e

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
  | _ => []

def spine : Nat → Expr → Option (List Expr × Expr)
  | 0,t => some ([],t)
  | n+1,.pi _ _ a t => (spine n t).map fun (as,r) => (a::as,r)
  | _,_ => none

/-- Laws that a hole may use. The law it is in is one of them: used on a part,
it is the hypothesis of the induction. -/
private def lawsFor (w : World) (all : List Module) (m : Module) : List (String × FnInfo × Expr) :=
  w.fns.filterMap fun (k,e) => do
    let .done f := e.state | none
    guard (f.law && declares all m (short k) == some (k.splitOn "[").head!)
    let (_,p) ← spine f.names.length (← (compute (expand w.defs f.ty)).toOption)
    return (short k,f,p)

/-- Laws with type parameters are checked where they are used. Before a proof
uses them, ask for them at the types that the program mentions. -/
def withGeneric (w : World) (all : List Module) (m : Module) : World :=
  let types := (w.fns.flatMap fun (_,e) => e.tps.map (·.2)).foldl (fun ts t => if ts.any (·.show true == t.show true) then ts else ts ++ [t]) []
  let asks := w.fns.flatMap fun (k,e) =>
    if e.decl.law && !e.decl.tparams.isEmpty && e.tps.isEmpty && declares all m (short k) == some k then
      ((e.decl.tparams.foldr (fun _ acc => types.flatMap fun t => acc.map (t :: ·)) [[]]).take 8).map ((k,·)) else []
  asks.foldl (fun w (k,ts) => match (demand {} k ts).run w with | .ok (_,w) => w | .error _ => w) w

/-- Take a variable apart, one new hole for each constructor. -/
private def split (w : World) (all : List Module) (m : Module) (x : String) (a : Expr) :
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

/-- Steps towards a proof, the likelier ones first. -/
private def proofSteps (w : World) (all : List Module) (m : Module) (h : Hole) : S (List (Syn × List String)) := do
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
  if let .sigma .. := goal then
    let (x,s) ← blank
    let (y,t) ← blank
    out := out ++ [(.tuple {} (.mk {} none "" (some s)) t,[x,y])]
  -- What is assumed: a contradiction closes the goal, and an equal goal too.
  for (x,a) in vars do
    match a with
    | .fam k ix =>
      if isEq k then
        if let some (.intro _ i _,.intro _ j _) := do return (← ix[ix.length-2]?,← ix.getLast?) then
          if i != j then out := out ++ [(call "absurd" [name x],[])]
      else if let some i := w.instOf k ix then
        if i.ctors.isEmpty && !i.opaque_ then out := out ++ [(.cases {} (name x) "" [],[])]
    | .pi _ _ (.fam k ix) (.fam n _) =>
      -- `x == y -> Never` where both sides agree already.
      if isEq k && ix.length ≥ 2 && ix[ix.length-1]? == ix[ix.length-2]? &&
          (w.env.families.lookup n).any fun (_,f) => f.rows.isEmpty then
        out := out ++ [(.cases {} (.call {} (name x) [name "refl"]) "" [],[])]
    | _ => pure ()
    if a == goal then out := out ++ [(name x,[])]
  let laws := lawsFor w all m
  let args := fun (f : FnInfo) (found : List (Nat × Expr)) => (List.range f.names.length).reverse.mapM fun i =>
    (found.lookup i).bind (quote w h)
  for (x,f,p) in laws do
    if let some xs := (matchShape f.names.length 0 p goal []).bind (args f) then out := out ++ [(call x xs,[])]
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
    if let .fam k _ := a then if isEq k then turns := turns ++ [(name x,false),(name x,true)]
  for back in [false,true] do
    if back then
      -- Before using an equation from right to left, open what blocks the goal.
      let blocked := (stuck goal).eraseDups.filterMap fun i => h.names[i]?
      let inGoal := (subterms goal).filterMap fun | .var i => h.names[i]? | _ => none
      for x in (blocked ++ inGoal ++ vars.map (·.1)).eraseDups do
        if let some a := vars.lookup x then
          if let some s ← split w all m x a then out := out ++ [s]
    for (e,b) in turns do
      if b == back then
        let (y,t) ← blank
        out := out ++ [(.rewrite {} back e t,[y])]
  -- Evidence built by hand.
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
            let parts ← (List.range n).reverse.mapM fun i => do
              match (known.lookup i).bind (quote w h) with
              | some t => return ((t,none) : Syn × Option String)
              | none => let (y,t) ← blank; return (t,some y)
            out := out ++ [(call c (parts.map (·.1)),parts.filterMap (·.2))]
  return out

/-- `all` with the proofs of other laws left out. No type depends on them, and
the contents of a hole may be checked while other holes are unknown (UK-H15).
A law that refers back to the one with the hole stays, because the two must
descend together. A Library is proved over what it uses alone: how that is
filled, it does not see. -/
private def around (m : Module) (law : String) (all : List Module) : List Module :=
  let all := if m.role == .library then all.filter fun n => (visible all m).contains n.name else all
  let laws := all.flatMap fun m => m.items.filterMap fun | .fn f => if f.law then f.body.map fun b => (f.name,b.refs []) else none | _ => none
  let back := laws.foldl (fun seen _ => laws.foldl (fun seen (y,ys) =>
    if !seen.contains y && ys.any (seen.contains ·) then y::seen else seen) seen) [law]
  all.map fun m => {m with items := m.items.map fun
    | .fn f => if f.law && f.body.isSome && !back.contains f.name then .fn {f with body := some (.hole f.pos (temporary "other" (m.name ++ ":" ++ f.name)))} else .fn f
    | i => i}

/-- Prove what `?x` asks for. Goals seen on the way down are not tried again. -/
partial def prove (all : List Module) (x : String) (depth splits : Nat) (seen : List Expr) (opened : List String := []) : S (Option (List Module)) := do
  let some (m,d) := siteOf all x | return none
  let some b ← look (around m d.name all) | return none
  let some h := wanted b x | return (if b.owed.any fun h => holeName h == x then none else some all)
  if depth == 0 || seen.contains h.goal then return none
  let w := withGeneric b.world all m
  for (step,new) in ← proofSteps w all m h do
    let opens := match step with | .cases _ _ _ (_::_::_) => 1 | _ => 0
    -- A variable that was taken apart may stay in scope; once is enough.
    let subject := match step with | .cases _ (.name _ y []) _ _ | .bind _ _ _ _ (.name _ y []) _ => [y] | _ => []
    if opens > splits || subject.any opened.contains then continue
    let mut now := plug x step all
    if new.isEmpty then
      if (← look (around m d.name now)).any fun b => !b.owed.any fun h => h.key.startsWith (m.name ++ ".?") && h.pos == step.pos && (h.kind matches .waiting _) then
        return some now
      continue
    let some _ ← look (around m d.name now) | continue
    let mut done := true
    for y in new do
      if done then
        match ← prove now y (depth-1) (splits-opens) (if new.length == 1 then h.goal::seen else []) (subject ++ opened) with
        | some next => now := next
        | none => done := false
    if done then return some now
    if (← get).left == 0 then return none
  return none

/-! Functions: read off the laws, or enumerated by size. -/

private partial def isPattern : Syn → Option Pat
  | .name p x [] => some (if isUpper x then .ctor p x [] else .var p x)
  | .call p (.name _ x []) xs => if isUpper x then (xs.mapM isPattern).map (.ctor p x) else none
  | .tuple p (.mk _ _ "" (some a)) b => do return .tuple p (← isPattern a) (← isPattern b)
  | _ => none

/-- Laws of the form `f(patterns) == result` are the definition of `f`. This
is the reading of a function in `Reread`, the other way around. -/
private def fromLaws (spec : Module) (impl : Module) (d : FnDecl) (rest : Syn) : Option Syn := do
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

private structure Maker where
  make : List Syn → Syn
  args : List Expr
  out : Expr

/-- Everything first-order that can build a value here. -/
private def makers (w : World) (all : List Module) (m : Module) (self : Option FnDecl) : List Maker :=
  let closed := fun t : Expr => !anyVar (fun _ => true) t && (t matches .fam ..)
  let fns := w.fns.filterMap fun (k,e) => do
    let .done f := e.state | none
    let base := (k.splitOn "[").head!
    guard (!f.law && f.key == k && declares all m (short base) == some base && !f.names.isEmpty)
    guard (!self.any fun d => d.name == short base)
    let (as,r) ← spine f.names.length f.ty
    guard ((r::as).all closed)
    return (⟨call (short base),as,r⟩ : Maker)
  let ctors := w.insts.flatMap fun i =>
    if i.opaque_ || !(visible all m).contains i.owner then [] else
    i.ctors.filterMap fun (c,j) => do
      let row ← (← w.env.families.lookup i.family).2.rows[j]?
      let as := row.fields.map fun f => (f.binding i.family).ty
      guard (as.all closed && row.result == i.sort)
      return (⟨call c,as,.fam i.family i.sort⟩ : Maker)
  ctors ++ fns

/-- Terms that cost about as much as checking a program once. -/
private def termsPerLook : Nat := 10

/-- Terms of each size, smallest first. Of terms that agree on every sample
input only the first is kept. Also says how many were tried, at most `tries`. -/
private partial def terms (w : World) (all : List Module) (m : Module) (d : FnDecl) (h : Hole) (most tries : Nat) : List Syn × Nat := Id.run do
  let some goal := (compute (expand w.defs h.goal)).toOption | return ([],0)
  let vars := locals h
  let scope : Scope := {mods := visible all m, ctx := h.ctx, names := h.names, live := false
                        vars := vars.map fun (x,_) => (x,.var (h.names.idxOf x))}
  let samples := inputs w h.ctx.reverse [[]]
  let mark := fun (t : Syn) (a : Expr) => match (check scope t a >>= full).run w with
    | .ok (e,_) => some (samples.mapM fun xs => (compute (subst xs e)).toOption)
    | .error _ => none
  let makers := makers w all m (some d)
  -- Calls of the function itself on parts of what it matches.
  let own := ownCalls vars
  let mut pool : List (Nat × Expr × Syn) := []
  let mut seen : List (Expr × List Expr) := []
  let mut tried := 0
  for (x,a) in vars do pool := pool ++ [(1,a,name x)]
  for (a,t) in own do pool := pool ++ [(2,a,t)]
  for size in List.range' 1 most do
    let mut fresh := []
    for k in makers do
      if fresh.length ≥ 300 || tried ≥ tries then break
      for xs in pick pool (tries-tried) k.args (size-1) do
        if fresh.length ≥ 300 || tried ≥ tries then break
        tried := tried+1
        let t := k.make xs
        match mark t k.out with
        | some v =>
          -- An incomplete sample vector cannot justify dropping a candidate.
          if let some results := v then
            unless results.isEmpty do
              if seen.contains (k.out,results) then continue
              seen := (k.out,results)::seen
          fresh := fresh ++ [(size,k.out,t)]
        | none => if (t.refs []).contains d.name then fresh := fresh ++ [(size,k.out,t)]
    pool := pool ++ fresh
  return (pool.filter (·.2.1 == goal)).mergeSort (fun a b => a.1 ≤ b.1) |>.map (·.2.2) |> (·,tried)
where
  inputs (w : World) : Ctx → List (List Expr) → List (List Expr)
    | [],done => done
    | b::bs,done =>
      let next := done.flatMap fun xs => (valuesOf w.env 3 (subst xs b.ty)).map (· :: xs)
      inputs w bs (next.take 40)
  /-- At most `most` rows of arguments. -/
  pick (pool : List (Nat × Expr × Syn)) (most : Nat) : List Expr → Nat → List (List Syn)
    | [],n => if n == 0 then [[]] else []
    | a::as,n => pool.foldl (fun rows (s,b,t) =>
        if rows.length < most && b == a && s ≤ n then rows ++ (pick pool (most-rows.length) as (n-s)).map (t :: ·) else rows) []
  ownCalls (vars : List (String × Expr)) : List (Expr × Syn) :=
    match (w.fns.lookup (m.name ++ "." ++ d.name)) with
    | some {state := .done f, ..} => match spine f.names.length f.ty with
      | some (as,r) =>
        let rows := as.foldr (fun a acc => ((vars.filter (·.2 == a)).flatMap fun (x,_) => acc.map (name x :: ·))) [[]]
        if as.isEmpty then [] else (rows.take 40).map fun xs => (r,call d.name xs)
      | none => []
    | _ => []

/-- Fill the holes `xs` in order, functions before laws. Up to `most` ways. -/
private partial def ways (all : List Module) (fns laws : List String) (most : Nat) (opens : Nat := 2) : S (List (List Module)) := do
  match fns with
  | [] =>
    let some b ← look all | return []
    let mine := laws.filterMap fun x => (siteOf all x).map fun (m,d) => m.name ++ "." ++ d.name
    unless (refuted b.world mine.contains).isEmpty do return []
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
    let some b ← look all | return []
    let some h := wanted b x | return ← ways all fns laws most
    let some (m,d) := siteOf all x | return []
    let mut out := []
    let whole := match d.body with | some (.hole _ y) => y == x | _ => false
    if whole then
      let rest := temporary "rest" x
      if let some t := (all.find? fun n => some n.name == m.of).bind fun s => fromLaws s m d (.hole {file := "search", col := (100000 + d.pos.line)} rest) then
        let now := plug x t all
        if let some b ← look now then
          let now := if (wanted b rest).isSome then now else prune rest now
          out := ← ways now ((if (wanted b rest).isSome then [rest] else []) ++ fns) laws most
    unless out.isEmpty do return out
    -- Small terms, then a match with smaller terms in its cases, then larger terms.
    let left := (← get).left
    let (found,tried) := terms b.world all m d h 7 (left * termsPerLook)
    set {(← get) with left := left - tried / termsPerLook}
    let brief := found.takeWhile fun t => size t ≤ 3
    let mut tries := brief.map fun t => (t,([] : List String))
    if opens > 0 then
      for (y,a) in locals h do
        if let .fam .. := a then
          if let some s ← split b.world all m y a then tries := tries ++ [s]
    tries := tries ++ (found.drop brief.length).map fun t => (t,[])
    for (t,new) in tries do
      if out.length ≥ most || (← get).left == 0 then break
      let now := plug x t all
      if let some b ← look now then
        if (refuted b.world).isEmpty then
          out := out ++ (← ways now (new ++ fns) laws (most - out.length) (if new.isEmpty then opens else opens-1))
    return out
where
  size (t : Syn) : Nat := match t with
    | .call _ _ xs => 1 + (xs.map size).sum
    | _ => 1
  /-- Remove a last case that nothing reaches. -/
  prune (x : String) (all : List Module) : List Module := all.map fun m => {m with items := m.items.map fun
    | .fn d => .fn {d with body := d.body.map fun
      | .cases p s e arms => .cases p s e (arms.filter fun (_,b) => match b with | .hole _ y => y != x | _ => true)
      | t => t}
    | i => i}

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
  told : List (String × Nat × List String)

/-- Replace what `f` answers for, in a term without binders. -/
partial def swap (f : Syn → Option Syn) (e : Syn) : Option Syn :=
  match f e with
  | some t => some t
  | none => match e with
    | .name .. => some e
    | .call p g xs => return .call p g (← xs.mapM (swap f))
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

/-- The names of parameters where a body is made for them: a parameter without
one gets one that nothing else has. -/
private def givenNames (used : List String) (ps : List Param) : List String :=
  let used := used ++ ps.map Param.name
  (ps.foldl (fun (xs,i) p => if p.name != "" then (xs ++ [p.name],i) else
    let i := ((List.range (used.length+1)).find? fun j => !used.contains s!"a{i+j}").getD 0 + i
    (xs ++ [s!"a{i}"],i+1)) ([],0)).1

/-- What a Spec says about how its hidden types are chosen: the types, and the
functions that the choice already decides. -/
private def choose (all : List Module) (s : Module) (shape : Choice) : List Item := Id.run do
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
  return types ++ done ++ (fns.filter fun d => !d.law && !known.contains d.name).filterMap fun d => (told values fns views d).map .fn

/-- One Impl and one Proof with a hole for everything that a Spec leaves open
and nobody fills. A hidden type is the author's to choose, unless `shape` says
how to guess it. -/
def outline (all : List Module) (which : Module → Bool := fun _ => true) (shape : Option Choice := none) : Err (List Module) := do
  let mut out := []
  for s in all do
    if s.role != .spec || !which s then continue
    let holes := s.items.filter isHole
    let fillers := all.filter (·.of == some s.name)
    let put := fun (d : FnDecl) => Item.fn {d with
      params := (givenNames (all.flatMap fun m => m.items.map Item.name) d.params).map (.mk d.pos none · none), out := none, body := some (.hole d.pos d.name)}
    let fns := holes.filterMap fun | .fn d => if d.law then none else some (put d) | _ => none
    let laws := holes.filterMap fun | .fn d => if d.law then some (put d) else none | _ => none
    let impl := (fillers.find? (·.role == .impl)).map (·.name)
    let mut chosen := []
    if impl.isNone then
      if let some t := holes.find? fun | .data _ => true | _ => false then
        match shape with
        | none => fail t.pos s!"write an Impl that chooses the type {t.name}; its functions may be holes"
        | some shape => chosen := choose all s shape
      unless fns.isEmpty && chosen.isEmpty do
        let items := chosen ++ fns.filter fun f => !chosen.any (·.name == f.name)
        out := out ++ [{pos := s.pos, role := .impl, name := "Found" ++ s.name, of := some s.name, items}]
    if !laws.isEmpty && !fillers.any (·.role == .proof) then
      out := out ++ [{pos := s.pos, role := .proof, name := "Shown" ++ s.name, of := some s.name
                      via := if fns.isEmpty && impl.isNone && chosen.isEmpty then none else some (impl.getD ("Found" ++ s.name)), items := laws}]
  return out

structure Filled (prepare : Builder) where
  /-- The program with its holes filled, read back from the text it prints. -/
  program : List Module
  checked : CheckedWorld prepare program

private def named (all : List Module) : List (String × Bool) :=
  all.flatMap fun m => m.items.flatMap fun
    | .fn d => ((d.body.map holesOf).getD []).map (·,d.law)
    | _ => []
where
  holesOf (t : Syn) : List String :=
    ((t.map id fun p y => .name p ("?" ++ y) []).refs []).filter (·.startsWith "?") |>.map fun x => (x.drop 1).toString

/-- Fill every hole in `all`. Each answer has been printed, read and accepted
as if someone had written it. -/
def fillHoles (all : List Module) (most : Nat := 1) (plan : Plan := {}) (prepare : Builder := build) :
    Err (List (Filled prepare) × Bool) := do
  let holes := (named all).eraseDups
  let laws := holes.filterMap fun (x,l) => if l then some x else none
  let (found,plan) := (ways all (holes.filterMap fun (x,l) => if l then none else some x) laws most).run plan
  -- What is not accepted is no answer.
  let done := found.filterMap fun p => (do
    let program := (← p.mapM fun m => parse m.name m.text).flatten
    return ({program, checked := release (← certify prepare program)} : Filled prepare) : Err (Filled prepare)).toOption
  return (done,plan.left == 0)

/-- Fill what the Specs of `all` leave open. Hidden types that nobody chose
are guessed, in one way after another. -/
def fillSpecs (all : List Module) (most : Nat := 1) (plan : Plan := {}) : List (Filled build) × Bool := Id.run do
  -- A guess is one of several, and a large program takes longer to check.
  let some_ := {plan with left := min plan.left (max 20 (150000 / (400 + textLength all))), length := 600 + textLength all}
  let (ways,plan) := match outline all with
    | .ok more => ([more],plan)
    | .error _ => (·,some_) <| [Choice.seen,.built,.point].filterMap fun shape => (outline all (shape := some shape)).toOption
  let mut out := false
  for more in ways do
    if let .ok (found@(_::_),short) := fillHoles (all ++ more) most plan then return (found,short)
    else out := true
  return ([],out)

end Surface
