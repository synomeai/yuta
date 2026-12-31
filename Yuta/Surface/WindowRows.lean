import Yuta.Surface.WindowFinite

/-! Decide grounded conditions and choose complete rows. A row contains
one result per ground operation, including all its successor states. -/
namespace Surface.Window
open Yuta.Term

def Query.read (p : Problem) (roots : Row) (v : Vector) (row : Row) (q : Query) : Option Expr := do
  if q.root == ":input" then
    if let some a := p.field v q.path then return a
    match q.path with
    | [a] => p.field v [a] <|> row.lookup a
    | a::w => p.field (← target (← row.lookup a)) w
    | [] => none
  else
    let x ← roots.lookup q.root
    if q.path.isEmpty then return x
    p.field (← target x) q.path

-- After the kernel has selected the fields of a returned data value,
-- an observation of a projected state can finally be read.
private partial def projected (p : Problem) (e : Expr) : Option (Expr × Expr) := do
  if let some (c,some x) := p.operation e then
    if let some u := target x then return (e,← p.field u [c.key])
  let children := match e with
    | .app f a | .sigma _ _ f a | .pack _ f a => [f,a]
    | .fam _ xs | .intro _ _ xs => xs
    | .elim _ _ _ _ x | .split x _ _ => [x]
    | _ => []
  children.findSome? (projected p)

private def reduce (p : Problem) : Nat → Expr → Err Expr
  | 0,_ => throw "work limit"
  | n+1,t => do
    let t ← compute t
    if let some (e,v) := projected p t then reduce p n (replace e v 0 t)
    else return t

private partial def closedValue : Expr → Bool
  | .intro ":state" .. => false
  | .intro _ _ xs => xs.all closedValue
  | .pack _ x y => closedValue x && closedValue y
  | _ => false

def instantiate (p : Problem) (env : List (Expr × Expr)) (t : Expr) : Err Expr :=
  do
    let mut current := t
    for _ in List.range (env.length + 1) do
      let next ← reduce p 128 (env.foldl (fun e (x,v) => replace x v 0 e) current)
      if next == current then break
      current := next
    return current

-- Keep relation constructors separate from the proof text. Equality and
-- vacuous implications contribute no names to the description of a value.
structure Evidence where
  source : String
  constructors : List String := []

-- None denotes an empty *closed* condition. Unsupported forms and failed
-- reductions must never be treated as evidence of emptiness.
partial def explain (p : Signature) (t : Expr) : Err (Option Evidence) := do
  match t with
  | .fam k ix =>
    unless ix.all closedValue do throw s!"unresolved index in {p.w.print [] t}"
    if isEq k then
      let b::a::_ := ix.reverse | throw "malformed equality"
      return if a == b then some {source := "refl"} else none
    let vs ← p.values t
    if vs.any containsState then throw "relation requires a hidden witness"
    let some v := vs.head? | return none
    let .intro family j _ := v | throw "expected a relation constructor"
    return some ⟨p.text v,[p.w.ctorName family j]⟩
  | .sigma _ _ a b =>
    let some l ← explain p a | return none
    let some r ← explain p (subst [.global ":proof"] b) | return none
    return some ⟨"(" ++ l.source ++ ", " ++ r.source ++ ")",l.constructors ++ r.constructors⟩
  | _ => throw s!"cannot decide {p.w.print [] t}"

def evidence (p : Problem) (t : Expr) : Err (Option String) := do
  return (← explain p.toSignature t).map Evidence.source

/-- A false premise discharges the branch. Only decide its conclusion
after checking the premises, which may themselves be indexed relations. -/
def implication (s : Signature) (premises : Row) (eval : Expr → Err Expr)
    (conclusion : Unit → Err (Option Evidence)) : Err (Option Evidence) := do
  for (h,t) in premises do
    if (← explain s (← eval t)).isNone then return some {source := Window.casesOn h []}
  conclusion ()

def Rule.proof (p : Problem) (roots : Row) (v : Vector) (row : Row) (r : Rule) : Err (Option Evidence) := do
  let env ← r.queries.mapM fun q => do
    let some a := q.read p roots v row | throw s!"missing answer for {term q.root q.path}"
    return (q.expr,a)
  implication p.toSignature r.premises (instantiate p env) fun _ => do
    explain p.toSignature (← instantiate p env r.goal)

def Rule.localKeys (r : Rule) (p : Problem) :=
  r.queries.filterMap fun q => do
    guard (q.root == ":input" && !p.window.contains q.path)
    let a ← q.path.head?
    guard (p.actions.any (·.key == a))
    return a

def Rule.rootKeys (r : Rule) := (r.queries.map Query.root).filter (· != ":input")

structure Table where
  roots : Row
  rows : List (Vector × Row)
  dead : List Vector

structure Budget where
  left : Nat := 5000000
  rejected : List Table := []

abbrev Work := StateT Budget (Except String)

def spend (n := 1) : Work Unit := do
  let fuel ← get
  if fuel.left < n then throw "work limit"
  set {fuel with left := fuel.left-n}

def holds (p : Problem) (roots : Row) (v : Vector) (row : Row) (rules : List Rule) : Work Bool := do
  for r in rules do
    spend
    match r.proof p roots v row with
    | .ok (some _) => continue
    | .ok none => return false
    | .error e => throw s!"{r.law.name}: {e}"
  return true

-- Fill the state slots of a result from left to right. The continuation
-- may stop as soon as one complete assignment works.
private partial def chooseValue (live : List Vector) (t : Expr) (k : Expr → Work (Option Row)) :
    Work (Option Row) := do
  if !containsState t then return ← k t
  match t with
  | .global ":hole" =>
    for u in live do
      spend
      if let some ans ← k (state u) then return some ans
    return none
  | .pack a x y =>
    chooseValue live x fun l => chooseValue live y fun r => k (.pack a l r)
  | .intro f j (x::xs) =>
    chooseValue live x fun u => chooseValue live (.intro f j xs) fun
      | .intro _ _ us => k (.intro f j (u::us))
      | _ => throw "constructor fields"
  | _ => throw "unknown result shape"

structure Cell where
  column : Column
  rules : List Rule
  copies : List (Nat × Nat)
  independent : Bool

/-- Schedule each condition as soon as all the cells it reads are known. -/
def schedule (p : Problem) (start : Bool) : List Rule × List Cell := Id.run do
  let cols := if start then p.starts else p.actions
  let keys := fun (r : Rule) => if start then r.rootKeys else r.localKeys p
  let rs := p.rules.filter fun r => r.variable_.isNone == start
  let mut cells := []
  let mut seen := []
  for c in cols do
    seen := c.key::seen
    let ready := rs.filter fun r => (keys r).contains c.key && (keys r).all seen.contains
    let copies := p.window.zipIdx.filterMap fun (w,i) => do
      guard (w.length > 1 && w.head? == some c.key)
      return (i,p.window.idxOf (w.drop 1))
    let independent := !(start && p.rules.any (fun r => r.variable_.isSome && !r.rootKeys.isEmpty)) &&
      !rs.any (fun r => (keys r).contains c.key && !(keys r).all seen.contains)
    cells := cells ++ [Cell.mk c ready copies independent]
  return (rs.filter (fun r => (keys r).isEmpty),cells)

def joint (p : Problem) (start : Bool) (roots : Row) (live : List Vector) (v : Vector)
    (except : Option (String × Expr)) (finish : Row → Work (Option Row)) :
    List Cell → Row → Work (Option Row)
  | [],row => finish row
  | c::cs,row => do
    for t in c.column.values do
      spend
      let r ← chooseValue live t fun u => do
        if except.any (fun (key,val) => key == c.column.key && val == u) then return none
        if let some next := target u then
          unless c.copies.all (fun (a,b) => v[a]? == next[b]?) do return none
        let now := (c.column.key,u)::row
        unless ← holds p (if start then now else roots) v now c.rules do return none
        if c.independent then return some now
        joint p start roots live v except finish cs now
      if let some now := r then
        if c.independent then return ← joint p start roots live v except finish cs now
        return some now
    return none

def witness (p : Problem) (plan : List Rule × List Cell) (roots : Row) (live : List Vector)
    (v : Vector) (except : Option (String × Expr) := none) : Work (Option Row) := do
  unless ← holds p roots v [] plan.1 do return none
  joint p false roots live v except (fun row => pure (some row)) plan.2 []

-- Charge actual visits, retaining the successful rows on the final round.
-- prune receives the same yes/no answers for this entire round.
def eliminate (p : Problem) (roots : Row) (vs : List Vector) : Work Table := do
  let plan := schedule p false
  let mut live := vs
  let mut dead := []
  for _ in List.range (vs.length+1) do
    let mut rows := []
    for v in live do
      spend
      if let some row ← witness p plan roots live v then rows := (v,row)::rows
    if rows.length == live.length then return ⟨roots,rows.reverse,dead⟩
    let pass := WindowModel.prune (fun _ v => (rows.lookup v).isSome) 1 live
    live := pass.live
    dead := dead ++ pass.dead
  throw "work limit"

def startsFor (p : Problem) (vs : List Vector) (except : Option (String × Expr))
    (finish : Row → Work (Option Row)) : Work (Option Row) := do
  let (rules,cells) := schedule p true
  unless ← holds p [] [] [] rules do return none
  joint p true [] vs [] except finish cells []

def mixed (p : Problem) := p.rules.any fun r => r.variable_.isSome && !r.rootKeys.isEmpty

def solution (p : Problem) (vs : List Vector) (except : Option (String × Expr) := none) :
    Work (Option Table × List Table) := do
  if !mixed p then
    let t ← eliminate p [] vs
    if t.rows.isEmpty then return (none,[t])
    let some roots ← startsFor p (t.rows.map Prod.fst) except (fun r => pure (some r)) | return (none,[t])
    return (some {t with roots},[])
  modify fun b => {b with rejected := []}
  let visit := fun row => do
    let t ← eliminate p row vs
    let good := !t.rows.isEmpty && row.all fun (_,x) => (targets x).all fun v => (t.rows.lookup v).isSome
    modify fun b => {b with rejected := t::b.rejected}
    return if good then some row else none
  let result ← startsFor p vs except visit
  let tables := (← get).rejected
  return if result.isSome then (tables.head?,[]) else (none,tables)

end Surface.Window
