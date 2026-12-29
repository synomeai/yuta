import Yuta.Surface.Guess
import Yuta.Surface.Exchange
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

/-- Whether `x` has been taken apart already: its value is known here. -/
private def valued (h : Hole) (x : String) : Bool := h.known.get.any fun k => k.head == x && k.value.isSome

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
  -- The part before it comes first: the rest is about what that is.
  | .sigma _ _ a t => stuck a ++ (stuck t).filterMap fun i => if i == 0 then none else some (i-1)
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
    -- 仕様だけを使う証明では、型引数のない法則も初めて使うまで保留される。
    if e.decl.law && e.tps.isEmpty && declares all m (short k) == some k &&
        (!e.decl.tparams.isEmpty || (e.state matches .pending)) then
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

/-- A step that loses nothing when the goal asks for something that exists: split
what has two independent parts, name what an equation determines, and take apart
what has one constructor. -/
private def sureStep (w : World) (all : List Module) (m : Module) (h : Hole) (opened : List String) : S (Option (Syn × List String)) := do
  let some goal@(.sigma _ _ _ t) := spelled h h.goal | return none
  if let some v := (witness t).bind (quote w h) then
    let (y,t) ← blank
    return some (.tuple {} (.mk {} none "" (some v)) t,[y])
  if !anyVar (· == 0) t then
    let (x,s) ← blank
    let (y,t) ← blank
    return some (.tuple {} (.mk {} none "" (some s)) t,[x,y])
  -- A law may say what the values are that some evidence is about.
  let told := (lawsFor w all m).flatMap fun (l,f,p) => (locals h).filterMap fun (x,a) => do
    let (as,_) ← spine f.names.length f.ty
    let n := as.length-1
    let .fam q ix := p | none
    guard (isEq q && as.length > 0)
    let found ← matchShape n 0 (← (compute (expand w.defs (← as.getLast?))).toOption) a []
    let .var i ← ix[ix.length-2]? | none
    let v ← if i == 0 then none else found.lookup (i-1)
    let xs ← (List.range n).reverse.mapM fun i => (found.lookup i).bind (quote w h)
    return (v,call l (xs ++ [name x]))
  if let some (_,e) := told.find? fun (v,_) => match v with | .var i => anyVar (· == i) goal | _ => false then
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
    if let .fam k ix := a then if isEq k then
      for (side,back) in [(ix[ix.length-2]?,false),(ix.getLast?,true)] do
        if side.any fun e => replace e (.univ 0) 0 goal != goal then turns := turns ++ [(name x,back)]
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
            let made := (call c (parts.map (·.1)),parts.filterMap (·.2))
            -- With nothing left to find it takes one look.
            out := if made.2.isEmpty then made::out else out ++ [made]
  return out ++ pair
where
  dependent : Expr → Bool | .sigma _ _ _ t => anyVar (· == 0) t | _ => false

/-- `all` with the proofs of other laws left out. No type depends on them, and
the contents of a hole may be checked while other holes are unknown (UK-H15).
A law that refers back to the one with the hole stays, because the two must
descend together. -/
private def around (m : Module) (law : String) (all : List Module) : List Module :=
  -- 別の仕様に対する候補が同時にあっても、補題は自分の組から見える仮定だけで探す。
  let all := if m.role == .proof && m.via.isNone then beside all [m] else all
  let laws := all.flatMap fun m => m.items.filterMap fun | .fn f => if f.law then f.body.map fun b => (f.name,b.refs []) else none | _ => none
  let back := laws.foldl (fun seen _ => laws.foldl (fun seen (y,ys) =>
    if !seen.contains y && ys.any (seen.contains ·) then y::seen else seen) seen) [law]
  all.map fun m => {m with items := m.items.map fun
    | .fn f => if f.law && f.body.isSome && !back.contains f.name then .fn {f with body := some (.hole f.pos (temporary "other" (m.name ++ ":" ++ f.name)))} else .fn f
    | i => i}

/-- Prove what `?x` asks for. Goals seen on the way down are not tried again. -/
partial def prove (all : List Module) (x : String) (depth splits : Nat) (seen : List Expr) (opened : List String := [])
    (seen_ : Option Built := none) : S (Option (List Module)) := do
  let some (m,d) := siteOf all x | return none
  let some b ← (match seen_ with | some b => pure (some b) | none => look (around m d.name all)) | return none
  let some h := wanted b x | return (if b.owed.any fun h => holeName h == x then none else some all)
  if depth == 0 || seen.contains h.goal then return none
  let w := withGeneric b.world all m
  let sure ← sureStep w all m h opened
  for ((step,new),i) in (sure.toList ++ (← proofSteps w all m h)).zipIdx do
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
      if (← look (around m d.name now)).any fun b => !b.owed.any fun h => h.key.startsWith (m.name ++ ".?") && h.pos == step.pos && (h.kind matches .waiting _) then
        return some now
      continue
    let some b ← look (around m d.name now) | continue
    let mut fresh := some b
    let mut done := true
    for y in new do
      if done then
        match ← prove now y (depth-1) (splits-opens) (if new.length == 1 then h.goal::seen else []) (subject ++ opened) fresh with
        | some next => now := next
        | none => done := false
        fresh := none
    if done then return some now
    if (← get).left == 0 || sure.isSome && i == 0 then return none
  return none

/-! Functions: read off the laws, or enumerated by size. -/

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

/-- One Impl and one Proof with a hole for everything that a Spec leaves open
and nobody fills. A hidden type is the author's to choose, unless a representation is requested. -/
def outline (all : List Module) (which : Module → Bool := fun _ => true) (representation : Option (Module → List Item × List Item) := none) : Err (List Module) := do
  let mut out := []
  for s in all do
    if s.role != .spec || !which s then continue
    let holes := s.items.filter fun i => isHole i && (fillersOf all s.name i.name).isEmpty
    let fillers := all.filter (·.of == some s.name)
    let put := fun (d : FnDecl) => Item.fn {d with
      params := (givenNames (all.flatMap fun m => m.items.map Item.name) d.params).map (.mk d.pos none · none), out := none, body := some (.hole d.pos d.name)}
    let fns := holes.filterMap fun | .fn d => if d.law then none else some (put d) | _ => none
    let laws := holes.filterMap fun | .fn d => if d.law then some (put d) else none | _ => none
    let impl := (fillers.find? (·.role == .impl)).map (·.name)
    -- A new name has no version number, also where it fills the second version.
    let called := fun (out : List Module) (x : String) =>
      let used := (all ++ out).map (·.name)
      let x := x ++ original s.name
      (x::(List.range used.length).map fun i => s!"{x}{i+2}").find? (!used.contains ·) |>.getD x
    let mut chosen := []
    let mut shown := []
    let mut found := impl
    if impl.isNone then
      if let some t := holes.find? fun | .data _ => true | _ => false then
        match representation with
        | none => fail t.pos s!"write an Impl that chooses the type {t.name}; its functions may be holes"
        | some make => (chosen,shown) := make s
      unless fns.isEmpty && chosen.isEmpty do
        let items := chosen ++ fns.filter fun f => !chosen.any (·.name == f.name)
        let name := called out "Found"
        found := some name
        out := out ++ [{pos := s.pos, role := .impl, name, of := some s.name, items}]
    if !laws.isEmpty && !fillers.any (·.role == .proof) then
      out := out ++ [{pos := s.pos, role := .proof, name := called out "Shown", of := some s.name
                      via := found, items := shown ++ laws}]
  return out

private def named (all : List Module) : List (String × Bool) :=
  all.flatMap fun m => m.items.flatMap fun
    | .fn d => ((d.body.map holesOf).getD []).map (·,d.law)
    | _ => []
where
  holesOf (t : Syn) : List String :=
    ((t.map id fun p y => .name p ("?" ++ y) []).refs []).filter (·.startsWith "?") |>.map fun x => (x.drop 1).toString

/-- `program` has the modules of `all` in their places, with the same
declarations, and then those of `more`. Only a declaration with a hole may
have another body. -/
def kept (all more program : List Module) : Bool :=
  let same := fun (m n : Module) => m.role == n.role && m.name == n.name && m.of == n.of && m.via == n.via &&
    m.items.length == n.items.length && (m.items.zip n.items).all fun (i,j) =>
      let open_ := !(named [{m with items := [i]}]).isEmpty
      let bare : Item → String := fun | .fn d => (Item.fn (if open_ then {d with body := none} else d)).text | i => i.text
      bare i == bare j
  let given := all ++ more
  program.length == given.length && (given.zip program).all fun (m,n) => same m n

/-- An answer of the search for `all`, with the modules `more` that it added.
How it was found does not matter: both properties were checked on the answer. -/
structure Filled (prepare : Builder) (all : List Module) where
  more : List Module
  /-- The program with its holes filled, read back from the text it prints. -/
  program : List Module
  checked : CheckedWorld prepare program
  /-- What was written is still there. -/
  kept : kept all more program = true

/-- Fill every hole in `all` and `more`. Each answer has been printed, read and
accepted as if someone had written it. -/
def fillHoles (all : List Module) (more : List Module := []) (most : Nat := 1) (plan : Plan := {}) (prepare : Builder := build) :
    Err (List (Filled prepare all) × Bool) := do
  let start := all ++ more
  let holes := (named start).eraseDups
  let laws := holes.filterMap fun (x,l) => if l then some x else none
  let (found,plan) := (ways start (holes.filterMap fun (x,l) => if l then none else some x) laws most).run plan
  -- What is not accepted is no answer.
  let done := found.filterMap fun p => (do
    let program := (← p.mapM fun m => reparse m.name m.text).flatten
    let checked := release (← certify prepare program)
    if kept : kept all more program then return {more, program, checked, kept}
    throw "the search changed what was written" : Err (Filled prepare all)).toOption
  return (done,plan.left == 0)

/-- Fill what the Specs of `all` leave open. Hidden types that nobody chose
are guessed, in one way after another. -/
def fillSpecs (all : List Module) (most : Nat := 1) (plan : Plan := {}) : List (Filled build all) × Bool := Id.run do
  -- A guess is one of several, and a large program takes longer to check. One
  -- that leaves only proofs to find is worth more.
  let guessed := fun (more : List Module) =>
    let left := max 20 (150000 / (400 + textLength all))
    let left := if (named more).all (·.2) then 10*left else left
    (more,{plan with left := min plan.left left, length := 600 + textLength all})
  let ways := match outline all with
    | .ok more => [(more,plan)]
    | .error _ => [false,true].filterMap fun constant =>
      (outline all (representation := some (choose all · constant))).toOption.map guessed
  let mut out := false
  for (more,plan) in ways do
    if let .ok (found@(_::_),short) := fillHoles all more most plan then return (found,short)
    else out := true
  return ([],out)

end Surface
