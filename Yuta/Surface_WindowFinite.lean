import Yuta.Surface_Window
import Yuta.Surface_Search

/-! The finite signature and grounded conditions. Terms are kernel terms from
the open Spec. Only the unknown operations have to be interpreted here. -/
namespace Surface.Window
open Yuta.Term

abbrev Word := List String
abbrev Vector := List Expr
abbrev Row := List (String × Expr)

-- A value containing hidden states uses these private nodes until printing.
def hole : Expr := .global ":hole"
def state (xs : Vector) : Expr := .intro ":state" 0 xs

def target : Expr → Option Vector
  | .intro ":state" _ xs => some xs
  | _ => none

partial def targets : Expr → List Vector
  | .intro ":state" _ v => [v]
  | .intro _ _ xs => xs.flatMap targets
  | .pack _ a b => targets a ++ targets b
  | _ => []

partial def containsState : Expr → Bool
  | .global ":hole" => true
  | .intro _ _ xs => xs.any containsState
  | .pack _ a b => containsState a || containsState b
  | _ => false

structure Signature where
  i : Input
  w : World

def Signature.key (s : Signature) (x : String) := s.i.spec.name ++ "." ++ x

def Signature.info (s : Signature) (f : FnDecl) : Err (List Expr × Expr) := do
  let some e := s.w.fns.lookup (s.key f.name) | throw s!"{f.name}: missing declaration"
  let .done d := e.state | throw s!"{f.name}: incomplete declaration"
  let t ← compute (expand s.w.defs d.ty)
  let some pair := spine f.params.length t | throw s!"{f.name}: dependent parameter list"
  return pair

partial def render (w : World) (tag : Vector → String) : Expr → String
  | .intro ":state" _ xs => tag xs
  | .intro k j xs =>
    if isEq k then "refl" else
    let c := (w.insts.find? (·.family == k)).bind fun i => i.ctors.find? (·.2 == j)
    app ((c.map Prod.fst).getD "refl") (xs.map (render w tag))
  | .pack _ a b => "(" ++ render w tag a ++ ", " ++ render w tag b ++ ")"
  | .global x => short x
  | x => w.print [] x

def Signature.text (s : Signature) := render s.w (fun _ => "@")

/-- Enumerate closed inhabitants, using the declared constructor telescope
and computing its result indices after substituting the fields. -/
def inhabitants (s : Signature) : Nat → Expr → Err (List Expr)
  | 0, _ => throw "recursive or excessively deep constructor fields"
  | n+1, t => do
    match t with
    | .sigma _ _ a b =>
      let mut out := []
      for x in ← inhabitants s n a do
        for y in ← inhabitants s n (← compute (subst [x] b)) do
          out := Expr.pack t x y :: out
          if out.length > 4096 then throw "work limit"
      return out.reverse
    | .fam k ix =>
      if k == s.key s.i.state then return [hole]
      if isEq k then
        let b::a::_ := ix.reverse | throw "malformed equality"
        return if a == b then [.intro k 0 [a]] else []
      let some (_,family) := s.w.env.families.lookup k | throw s!"unknown family {k}"
      let mut out := []
      for (c,j) in family.rows.zipIdx do
        let mut args := [[]]
        for f in c.fields do
          let mut more := []
          for xs in args do
            let a ← compute (subst xs (f.binding k).ty)
            let vs ← inhabitants s n a
            if vs.length + more.length > 4096 then throw "work limit"
            more := more ++ vs.map (·::xs)
          args := more
        for xs in args do
          if (← c.result.mapM fun e => compute (subst xs e)) == ix then
            out := Expr.intro k j xs.reverse :: out
        if out.length > 4096 then throw "work limit"
      return out.reverse
    | _ => throw s!"cannot enumerate {s.w.print [] t}"

def Signature.values (s : Signature) (t : Expr) := inhabitants s (s.i.data.length + 8) t

def pattern (i : Input) (f : FnDecl) (args : List String) :=
  let ps := if f.params.any i.stateParam then args.insertIdx (f.params.findIdx i.stateParam) "@" else args
  app f.name ps

def applyAt (a x : String) := a.replace "@" x

def term (x : String) (w : Word) := w.foldl (fun s a => applyAt a s) x

structure Column where
  key : String
  fn : FnDecl
  args : List Expr
  values : List Expr
  deriving Inhabited

def Column.start (c : Column) := !c.key.contains "@"
def Column.observer (c : Column) := !c.start && !c.values.any containsState
def Column.transition (c : Column) := c.values == [hole]

structure Query where
  expr : Expr
  root : String
  path : Word
  deriving BEq, Inhabited

structure Rule where
  law : FnDecl
  fixed : List (String × String)
  variable_ : Option String
  premises : List (String × Expr)
  goal : Expr
  queries : List Query
  deriving Inhabited

structure Problem extends Signature where
  columns : List Column
  window : List Word
  rules : List Rule

def Problem.sensors (p : Problem) := p.columns.filter Column.observer
def Problem.starts (p : Problem) := p.columns.filter Column.start
def Problem.actions (p : Problem) := p.columns.filter fun c => !c.start && !c.observer

def Problem.sensor (p : Problem) (w : Word) : Column :=
  (p.columns.find? (fun c => some c.key == w.getLast?)).getD default

def Problem.field (p : Problem) (v : Vector) (w : Word) := v[p.window.idxOf w]?

def unapply : Expr → List Expr → Option (String × List Expr)
  | .app f x, xs => unapply f (x::xs)
  | .global k, xs => some (k,xs)
  | _, _ => none

def Problem.operation (p : Problem) (e : Expr) : Option (Column × Option Expr) := do
  let (k,args) ← unapply e []
  let c ← p.columns.find? fun c =>
    p.key c.fn.name == k && c.fn.params.length == args.length &&
    (if c.start then args else args.eraseIdx (c.fn.params.findIdx p.i.stateParam)) == c.args
  return (c, args[c.fn.params.findIdx p.i.stateParam]?)

private partial def chain (p : Problem) (e : Expr) : Option (String × Word) := do
  if e == .global ":input" then return (":input",[])
  let (c,arg) ← p.operation e
  guard c.transition
  let some x := arg | return (c.key,[])
  let (root,w) ← chain p x
  return (root,w ++ [c.key])

private def subterms (e : Expr) : List Expr :=
  match e with
    | .app f a => [f,a]
    | .fam _ xs | .intro _ _ xs => xs
    | .sigma _ _ a b | .pack _ a b => [a,b]
    | .elim _ _ _ bs x => x::bs
    | .split x _ b => [x,b]
    | .lam _ _ _ b => [b]
    | _ => []

-- Finite arguments can themselves be observations. Collect the reads for
-- every possible call, but let kernel computation select the actual one.
private partial def dynamicArg (p : Problem) (e : Expr) : Option (Expr × List Expr) := Id.run do
  if let some (k,args) := unapply e [] then
    let cols := p.columns.filter fun c => p.key c.fn.name == k && c.fn.params.length == args.length
    if let c::_ := cols then
      let visible := if c.start then args else args.eraseIdx (c.fn.params.findIdx p.i.stateParam)
      for (x,j) in visible.zipIdx do
        let domain := (cols.filterMap fun col => col.args[j]?).eraseDups
        if !domain.contains x then return some (x,domain)
  return (subterms e).findSome? (dynamicArg p)

-- A read on a pure state chain becomes a window question. Structured
-- outputs remain whole until kernel reduction selects their components.
private partial def queries (p : Problem) (e : Expr) : Err (List Query) := do
  if let some (c,arg) := p.operation e then
    if c.start && !c.transition then return [⟨e,c.key,[]⟩]
    if let some x := arg then
      if let some (root,w) := chain p x then
        if c.observer then return [⟨e,root,w ++ [c.key]⟩]
        if !c.transition && root == ":input" && w.isEmpty then return [⟨e,root,[c.key]⟩]
        throw s!"cannot observe a structured transition along {term root (w ++ [c.key])}"
  return (← (subterms e).mapM (queries p)).flatten

private partial def allQueries (p : Problem) (t : Expr) : StateT Nat (Except String) (List Query) := do
  let left ← get
  if left == 0 then throw "work limit"
  set (left - 1)
  let some (x,domain) := dynamicArg p t | return ← MonadExcept.ofExcept (queries p t)
  let mut qs ← allQueries p x
  for value in domain do
    let e ← MonadExcept.ofExcept (compute (replace x value 0 t))
    if t == e then throw "could not ground a visible argument under a binder"
    qs := qs ++ (← allQueries p e)
  return qs.eraseDups

def claim (s : Signature) : Expr → Bool
  | .fam k ix => isEq k || (s.w.instOf k ix).any fun inst => ix.length > inst.sort.length
  | _ => false

def ground (s : Signature) (f : FnDecl) (params : List Expr) : Err (List (List (String × Expr))) := do
  let mut rows := [[]]
  for (q,t) in f.params.zip params do
    if s.i.stateParam q || (f.law && claim s t) then continue
    let vs ← s.values t
    if vs.isEmpty || vs.any containsState then throw s!"{q.name}: empty or hidden argument {ty q}"
    if rows.length * vs.length > 4096 then throw "work limit"
    rows := rows.flatMap fun row => vs.map fun v => row ++ [(q.name,v)]
  return rows

-- A law may itself supply an inhabitant even without a closed operation.
-- Detect this before pruning: if every row dies, initial conditions would
-- otherwise never be visited. Leave witness elimination to Conflict.
private def hiddenWitness (p : Problem) : Expr → Bool
  | .sigma _ _ a b => hiddenWitness p a || hiddenWitness p b
  | .fam k _ => k == p.key p.i.state
  | _ => false

/-- Specialize a checked telescope. The caller supplies values for ordinary
arguments (including symbolic observations). The rest are premises. -/
def conditions (l : FnDecl) (ps : List Expr) (t : Expr) (row : Row) :
    Err (List (String × Expr) × Expr) := do
  let mut env := []
  let mut premises := []
  for (q,a) in l.params.zip ps do
    if let some v := row.lookup q.name then env := v::env
    else
      premises := premises ++ [(q.name,← compute (subst env a))]
      env := Expr.global (":" ++ q.name)::env
  return (premises,← compute (subst env t))

private def rulesFor (p : Problem) (l : FnDecl) : Err (List Rule) := do
  let (ps,t) ← p.info l
  let x := (l.params.find? p.i.stateParam).map Param.name
  let mut rules := []
  for row in ← ground p.toSignature l ps do
    let inputs := x.toList.map fun a => (a,Expr.global ":input")
    let (premises,goal) ← conditions l ps t (row ++ inputs)
    if hiddenWitness p goal then throw s!"the conclusion requires a witness of hidden type {p.i.state}"
    let (reads,_) ← ((goal::premises.map Prod.snd).mapM (allQueries p)).run 4096
    let qs := reads.flatten.eraseDups
    let fixed := row.map fun (k,v) => (k,p.text v)
    rules := ⟨l,fixed,x,premises,goal,qs⟩::rules
  return rules.reverse

def normalize (s : Signature) : Err Problem := do
  let mut cs := []
  for f in s.i.ops do
    let (params,t) ← s.info f
    let vs ← (s.values t).mapError fun e => s!"{f.name}: {e}"
    if vs.isEmpty then throw s!"{f.name}: empty result {result f}"
    for row in ← (ground s f params).mapError fun e => s!"{f.name}: {e}" do
      let args := row.map Prod.snd
      cs := cs ++ [Column.mk (pattern s.i f (args.map s.text)) f args vs]
  let sensors := cs.filter Column.observer
  let mut window := sensors.map fun o => [o.key]
  let p : Problem := ⟨s,cs,window,[]⟩
  let mut rules := []
  for l in s.i.laws do
    let rs ← (rulesFor p l).mapError fun e => s!"{l.name}: {e}"
    for r in rs do
      for q in r.queries do
        if !sensors.any (fun c => some c.key == q.path.getLast?) then continue
        let tail := if q.root == ":input" then q.path.drop 1 else q.path
        for j in List.range tail.length do
          unless window.contains (tail.drop j) do window := window ++ [tail.drop j]
    rules := rules ++ rs
    if rules.length > 10000 then throw "work limit"
  return {p with window,rules}

end Surface.Window
