import Surface.Parse
import research.UK2.Request
import research.UK2.Normalization

/-! Names in scope and the kernel declarations made so far. Everything here
produces kernel terms; nothing here decides whether a term is accepted. -/
namespace Surface
open UK2 UK2.Expr
open YutaUsage (Mode Calls)

def reuse : Mode := .pass .reuse

/-- The name in the source, without its module and its type arguments. -/
def short (key : String) : String := ((key.splitOn "[").head!.splitOn ".").getLast!

def modeName (m : Mode) : String := ((usages.find? (·.2 == m)).map Prod.fst).getD ""

/-- In full, the text tells different types apart. -/
partial def TRef.show (full : Bool) : TRef → String
  | .pair b c x y => s!"({part b x}, {part c y})"
  | .fn once m x y => s!"(({if m == lin then "once " ++ x.show full else part m x}) {if once then "-o" else "->"} {y.show full})"
  | .mk k [] => if full then k else short k
  | .mk k as => (if full then k else short k) ++ "[" ++ ", ".intercalate (as.map (TRef.show full)) ++ "]"
where
  part (m : Mode) (t : TRef) := (if full then modeName m ++ " " else "") ++ t.show full

/-- Types that refer to each other share one kernel family, told apart by a
leading sort index. -/
structure Inst where
  ref : TRef
  owner : String
  family : String
  sort : List Expr := []
  info : Bool
  /-- Constructor names with their kernel tags. -/
  ctors : List (String × Nat)
  /-- No constructors are known, because the hole was not filled. -/
  opaque_ : Bool := false
  deriving Inhabited

structure FnInfo where
  key : String
  names : List String
  law : Bool
  ty : Expr
  /-- A resource without parameters is made afresh at each mention, so the
  kernel sees a function of nothing. -/
  thunk : Bool := false
  deriving Inhabited

inductive State where
  | pending | busy | done (f : FnInfo)
  deriving Inhabited

/-- One declared function name. `scope` lists the modules it may see. -/
structure FnEntry where
  decl : FnDecl
  scope : List String
  tps : List (String × TRef) := []
  state : State := .pending
  deriving Inhabited

/-- A known function as conversion sees it. `small` lists, for each parameter,
the constants worth trying when a call has simplified past recognition. -/
structure Shape where
  key : String
  arity : Nat
  body : Expr
  small : List (List Expr) := []
  deriving Inhabited

/-- `Γ ⊢ ?m : A`, the one form of everything that is missing. It is stored as
an unknown constant of type `Γ → A`, applied to the variables of `Γ` where it
is used, so nothing about it is new to the kernel. -/
inductive Missing where
  /-- Left open by a Spec. Whoever uses it must accept every filler. -/
  | assumed
  /-- Written as `?m`. Its author still has to give one term. -/
  | wanted
  /-- A step that cannot be decided before other holes are filled. -/
  | waiting (why : String)
  deriving Inhabited

structure Hole where
  key : String
  pos : Pos
  kind : Missing
  names : List String
  ctx : Ctx
  goal : Expr
  /-- The goal and the context as text, one line for each name. -/
  asks : String := ""
  known : List String := []
  /-- The variables of `ctx` that have a name in the source. -/
  mine : List String := []
  /-- For each single-use variable of `ctx`, who may use it. -/
  budget : List (Nat × String) := []
  /-- Variables that name a call which waits, each with that call. -/
  calls : List (Expr × Expr) := []
  deriving Inhabited

structure World where
  holes : List Hole := []
  env : Env := {}
  /-- Laws whose proofs were checked without counting uses, newest first, with
  type and proof. In `env` each is an unknown constant; see `World.audited`. -/
  unspent : List (String × Expr × Expr) := []
  /-- Laws of a Spec with a single-use parameter. Only laws may use them, so
  that their proofs need not count uses either. -/
  lawHoles : List String := []
  types : List (String × DataDecl × List String) := []
  insts : List Inst := []
  fns : List (String × FnEntry) := []
  /-- Which module fills the holes of a given module. -/
  fillers : List (String × String) := []
  /-- Whether a missing filler leaves an unknown instead of an error. -/
  assume : Bool := false
  /-- Bodies used by conversion, with earlier functions expanded. -/
  defs : List (String × Expr) := []
  /-- Normal bodies under their parameters, used only to print terms. -/
  shapes : List Shape := []
  equalities : List (Expr × String) := []
  /-- When printing for these modules, types they cannot open stay closed. -/
  readers : Option (List String) := none
  /-- Set when a branch uses a recursive part itself, not only its result. -/
  firstTry : Bool := false
  deriving Inhabited

abbrev M := StateT World Err

def failAt (p : Pos) (msg : String) : M α := throw s!"{p.show}: {msg}"

def normal (t : Expr) : M Expr := compute t

def full (t : Expr) : M Expr := return expand (← get).defs t

def isEq (k : String) : Bool := k.startsWith "="

/-- Remove `n` unused binders below `cut`. -/
def lower (n cut : Nat) : Expr → Expr := mapVars (fun d i => .var (i-n+d)) cut

def anyVar (p : Nat → Bool) (t : Expr) : Bool :=
  mapVars (fun d i => if p i then .univ 0 else .var (i+d)) 0 t != t

def uses (i : Nat) : Expr → Bool := anyVar (· == i)

/-- A cheap test that two terms may be equal, before comparing them whole. -/
def sameHead : Expr → Expr → Bool
  | .elim i _ _ _ x,.elim j _ _ _ y => i == j && sameHead x y
  | .intro i j _,.intro k l _ => j == l && i == k
  | .fam i _,.fam j _ => i == j
  | .app f _,.app g _ => sameHead f g
  | .split x _ _,.split y _ _ => sameHead x y
  | .pi ..,.pi .. | .lam ..,.lam .. | .sigma ..,.sigma .. | .pack ..,.pack .. => true
  | .var _,.var _ | .global _,.global _ | .univ _,.univ _ => true
  | _,_ => false

/-- Replace every occurrence of `x`, including under binders. -/
partial def replace (x y : Expr) (d : Nat) (e : Expr) : Expr :=
  if sameHead e x && e == lift d x then lift d y else
  let go := replace x y d
  let under := replace x y (d+1)
  match e with
  | .pi k b a t => .pi k b (go a) (under t)
  | .lam k b a t => .lam k b (go a) (under t)
  | .sigma b c a t => .sigma b c (go a) (under t)
  | .app f v => .app (go f) (go v)
  | .pack a u v => .pack (go a) (go u) (go v)
  | .split v m b => .split (go v) (under m) (replace x y (d+2) b)
  | .fam i vs => .fam i (vs.map go)
  | .intro i j vs => .intro i j (vs.map go)
  | .elim i r m bs v => .elim i r (go m) (bs.map go) (go v)
  | t => t

partial def namesFamily (k : String) : Expr → Bool
  | .fam i xs | .intro i _ xs => i == k || xs.any (namesFamily k)
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => namesFamily k a || namesFamily k t
  | .pack a t u | .split a t u => [a,t,u].any (namesFamily k)
  | .elim i _ m bs x => i == k || (m::x::bs).any (namesFamily k)
  | _ => false

/-- Whether `t` takes apart a value of family `k`. -/
partial def opensFamily (k : String) : Expr → Bool
  | .fam _ xs | .intro _ _ xs => xs.any (opensFamily k)
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => opensFamily k a || opensFamily k t
  | .pack a t u | .split a t u => [a,t,u].any (opensFamily k)
  | .elim i _ m bs x => i == k || (m::x::bs).any (opensFamily k)
  | .var _ | .univ _ | .global _ => false

/-- `t` as a function of `x`, under one new binder. -/
def abstractAt (x t : Expr) : Expr := replace (lift 1 x) (.var 0) 0 (lift 1 t)

def pairUp (xs : List α) (ys : List β) : Option (List (α × β)) :=
  if xs.length == ys.length then some (xs.zip ys) else none

/-! Printing. A stuck call is stored as its unfolded body, so messages match
subterms against the known bodies to recover the source name. -/
partial def matchShape (n : Nat) (d : Nat) (pat t : Expr) (acc : List (Nat × Expr)) :
    Option (List (Nat × Expr)) := do
  let many := fun (ps ts : List Expr) acc => do
    (← pairUp ps ts).foldlM (fun acc (p,t) => matchShape n d p t acc) acc
  match pat,t with
  | .var i,_ =>
    if i < d then guard (t == .var i); return acc
    guard (i-d < n)
    guard (!anyVar (· < d) t)
    let v := lower d 0 t
    match acc.lookup (i-d) with
    | some u => guard (u == v); return acc
    | none => return (i-d,v)::acc
  | .univ i,.univ j => guard (i == j); return acc
  | .global i,.global j => guard (i == j); return acc
  | .pi _ b a t,.pi _ c x y | .lam _ b a t,.lam _ c x y =>
    guard (b == c); matchShape n (d+1) t y (← matchShape n d a x acc)
  | .sigma b c a t,.sigma e f x y =>
    guard (b == e && c == f); matchShape n (d+1) t y (← matchShape n d a x acc)
  | .app a t,.app x y => many [a,t] [x,y] acc
  | .pack a b c,.pack x y z => many [a,b,c] [x,y,z] acc
  | .split a m b,.split x k y =>
    matchShape n (d+2) b y (← matchShape n (d+1) m k (← matchShape n d a x acc))
  | .fam i xs,.fam j ys => guard (i == j); many xs ys acc
  | .intro i a xs,.intro j b ys => guard (i == j && a == b); many xs ys acc
  | .elim i p m bs x,.elim j q k cs y => guard (i == j && p == q); many (m::x::bs) (k::y::cs) acc
  | _,_ => none

/-- Recover the arguments that turn a known body into `t`. -/
def Shape.solve (f : Shape) (t : Expr) : Option (List Expr) := do
  let direct := do
    let found ← matchShape f.arity 0 f.body t []
    (List.range f.arity).reverse.mapM fun i => found.lookup i
  if direct.isSome then return ← direct
  let (.elim i p _ _ (.var x),.elim j q _ _ y) := (f.body,t) | none
  guard (i == j && p == q && x < f.arity && f.arity ≤ 4)
  let choices := f.small.zipIdx.map fun (xs,k) => if f.arity-1-k == x then [y] else xs
  let rows := choices.foldr (fun xs acc => xs.flatMap fun x => acc.map (x :: ·)) [[]]
  rows.find? fun xs => match compute (subst xs.reverse f.body) with
    | .ok u => u == t
    | .error _ => false

def World.instOf (w : World) (k : String) (ix : List Expr) : Option Inst :=
  w.insts.find? fun i => i.family == k && i.sort.isPrefixOf ix

def World.ctorName (w : World) (k : String) (j : Nat) : String :=
  ((w.insts.filter (·.family == k)).findSome? fun i =>
    (i.ctors.find? (·.2 == j)).map Prod.fst).getD s!"{k}#{j}"

private def args (xs : List String) := if xs.isEmpty then "" else "(" ++ ", ".intercalate xs ++ ")"

partial def World.print (w : World) (names : List String) (t : Expr) : String :=
  let go := w.print names
  let fresh := s!"x{names.length}"
  let under := w.print (fresh::names)
  match t with
  | .var i => names[i]?.getD s!"#{i}"
  | .univ _ => "Type"
  | .global k => short k
  | .fam k xs =>
    if isEq k then
      match xs.reverse with
      | b::a::_ => s!"{go a} == {go b}"
      | _ => k
    else match w.instOf k xs with
      | some i => i.ref.show false ++ args ((xs.drop i.sort.length).map go)
      | none => k
  | .intro k j xs =>
    if isEq k then "refl" else
    let owner := w.insts.find? fun i => i.family == k && i.ctors.any (·.2 == j)
    match w.readers,owner with
    | some mods,some i => if mods.contains i.owner then w.ctorName k j ++ args (xs.map go) else s!"<{short i.ref.key}>"
    | _,_ => w.ctorName k j ++ args (xs.map go)
  | _ =>
    let folded := w.shapes.findSome? fun f => do
      return short f.key ++ args ((← f.solve t).map go)
    folded.getD <| match t with
      | .pi _ _ a b => s!"({fresh}: {go a}) -> {under b}"
      | .sigma _ _ a b => s!"({fresh}: {go a}, {under b})"
      | .lam _ _ _ b => s!"fn({fresh}) " ++ "{ " ++ under b ++ " }"
      | .app .. =>
        let rec spine : Expr → List Expr → Expr × List Expr
          | .app f x,xs => spine f (x::xs)
          | f,xs => (f,xs)
        let (f,xs) := spine t []
        match w.holes.find? fun h => f == .global h.key && !(h.kind matches .assumed) with
        | some h =>
          -- The substitution that waits at a hole, for the names its author knows.
          let known := (h.names.reverse.zip xs).filter fun (n,x) => h.mine.contains n && go x != n
          let subst := ", ".intercalate (known.map fun (n,x) => s!"{n} := {go x}")
          go f ++ (if subst == "" then "" else s!"[{subst}]")
        | none => go f ++ args ((xs.filter fun x => !(x matches .intro "nothing" ..)).map go)
      | .pack _ x y => s!"({go x}, {go y})"
      | .split x _ _ => s!"(open {go x})"
      | .elim _ _ _ _ x => s!"(match {go x} ...)"
      | _ => "?"

/-! Local scope. Variables are kernel terms, so a matched variable can be
replaced by the constructor it turned out to be. -/
structure RecSite where
  fn : String
  /-- Position of the argument that gets smaller. -/
  at_ : Nat
  arity : Nat
  /-- Positions that the recursive result still takes. -/
  open_ : List Nat
  part : Expr
  result : Expr
  deriving Inhabited

/-- A call that waits for the value of a variable, such as `f(n, _)` with
unknown `n`, spelled out in full. A law speaks of it as the variable `name`,
with `proof : name == call`. -/
structure Waiting where
  name : Expr
  call : Expr
  proof : Expr
  type : Expr
  deriving Inhabited

/-- The variable that a call waits for. The recursion may return a function,
applied to the arguments that change, and that function may have a name. -/
def waitsFor : Expr → Option Nat
  | .app (.var i) _ => some i
  | .elim _ _ _ _ (.var i) => some i
  | .app f _ => waitsFor f
  | _ => none

/-- Whether the name still stands for an unknown result. Matching the result
puts a constructor there. -/
def Waiting.unknown (w : Waiting) : Bool := w.name matches .var _

/-- How to say things: the name for a call that waits, or the call once its
variable is known, since it can go on then. -/
def Waiting.better (w : Waiting) : Option (Bool × Expr × Expr) :=
  if (waitsFor w.call).isSome then some (true,w.call,w.name)
  else if w.unknown then some (false,w.name,w.call)
  else none

structure Scope where
  mods : List String
  tps : List (String × TRef) := []
  ctx : Ctx := []
  names : List String := []
  vars : List (String × Expr) := []
  sites : List RecSite := []
  /-- False inside types and index arguments, where nothing is consumed. -/
  live : Bool := true
  law : Bool := false
  waiting : List Waiting := []
  /-- The declaration that this belongs to. -/
  inside : String := ""
  /-- Whether the next match of a function hands its branches evidence about
  the indices, as every match of a law does. -/
  keep : Bool := false
  deriving Inhabited

def Scope.mapTerms (s : Scope) (f : Expr → Expr) : Scope :=
  {s with
    vars := s.vars.map fun (x,t) => (x,f t)
    sites := s.sites.map fun r => {r with part := f r.part, result := f r.result}
    waiting := s.waiting.map fun w => ⟨f w.name,f w.call,f w.proof,f w.type⟩}

/-- What to replace in this scope, and by what, with the equation for it.
Calls that can go on come first. A name may occur in a later call, so the
others go from the oldest to the newest. -/
def Scope.sayings (s : Scope) : List (Waiting × Bool × Expr × Expr) :=
  let all := s.waiting.reverse.filterMap fun w => w.better.map (w,·)
  all.filter (!·.2.1) ++ all.filter (·.2.1)

/-- Write the waiting calls out again. -/
def Scope.spell (s : Scope) (t : Expr) : Expr :=
  s.waiting.foldl (fun t w => if w.unknown then replace w.name w.call 0 t else t) t

/-- Enter binders, newest first, without naming them. -/
def Scope.enter (s : Scope) (bs : Ctx) (names : List String) : Scope :=
  {s.mapTerms (lift bs.length) with ctx := bs ++ s.ctx, names := names ++ s.names}

def Scope.push (s : Scope) (b : Binder) (x : String) : Scope :=
  let t := s.enter [b] [if x == "" || x == "_" then s!"x{s.ctx.length}" else x]
  if x == "" || x == "_" then t else {t with vars := (x,.var 0)::t.vars}

def Scope.still (s : Scope) : Scope := {s with live := false, inside := ""}

/-- Whether a proof is written here, not a type or an index argument, whose
terms must stay as they compute. -/
def Scope.proving (s : Scope) : Bool := s.law && s.inside != ""

/-- The names of `ctx` as its author knows them. A binder that a step of the
elaborator entered has no name of its own, but the source may have given one
to its value. -/
def Scope.titles (s : Scope) : List String := s.names.zipIdx.map fun (y,i) =>
  match s.vars.find? fun (x,t) => t == .var i && s.vars.lookup x == some t with
  | some (x,_) => x
  | none => y

def pretty (s : Scope) (t : Expr) : M String := do
  let w ← get
  return w.print s.titles (((compute (s.spell t)).toOption).getD t)

/-- Whether a term is still unknown because of a hole in a body. -/
partial def unsettled (w : World) : Expr → Bool
  | .global k => w.holes.any fun h => h.key == k && !(h.kind matches .assumed)
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => unsettled w a || unsettled w t
  | .pack a t u | .split a t u => [a,t,u].any (unsettled w)
  | .fam _ xs | .intro _ _ xs => xs.any (unsettled w)
  | .elim _ _ m bs x => (m::x::bs).any (unsettled w)
  | _ => false

def typeOf (s : Scope) (t : Expr) : M Expr := do
  if let .var i := t then
    if let some b := s.ctx[i]? then return ← normal (lift (i+1) b.ty)
  normal (← infer (← get).env limit false s.ctx (← full t)).ty

/-! Laws checked where nothing is consumed. The proof of such a law may mention
a single-use value any number of times, since it is never run. The kernel has
the rule already: an index argument is checked without counting. So the proof
is kept as the index argument of a constant function, and the unchanged audit
checks it there. -/

/-- Whether a term names a constant with property `p`. -/
partial def anyGlobal (p : String → Bool) : Expr → Bool
  | .global k => p k
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => anyGlobal p a || anyGlobal p t
  | .pack a t u | .split a t u => [a,t,u].any (anyGlobal p)
  | .fam _ xs | .intro _ _ xs => xs.any (anyGlobal p)
  | .elim _ _ m bs x => (m::x::bs).any (anyGlobal p)
  | .var _ | .univ _ => false

def namesAny (ks : List String) : Expr → Bool := anyGlobal ks.contains

/-- Laws that only other laws may use: the proofs that nothing counted, and
the holes whose filler may be such a proof. -/
def World.lawOnly (w : World) : List String := w.unspent.map (·.1) ++ w.lawHoles

/-- Turn the constants `ks`, newest first, into the variables just outside `t`. -/
def bindGlobals (ks : List String) (d : Nat) : Expr → Expr
  | .global k => match ks.idxOf? k with
    | some i => .var (d+i)
    | none => .global k
  | .var i => .var (if i < d then i else i+ks.length)
  | .univ l => .univ l
  | .pi k b a t => .pi k b (bindGlobals ks d a) (bindGlobals ks (d+1) t)
  | .lam k b a t => .lam k b (bindGlobals ks d a) (bindGlobals ks (d+1) t)
  | .sigma b c a t => .sigma b c (bindGlobals ks d a) (bindGlobals ks (d+1) t)
  | .app f x => .app (bindGlobals ks d f) (bindGlobals ks d x)
  | .pack s x y => .pack (bindGlobals ks d s) (bindGlobals ks d x) (bindGlobals ks d y)
  | .split x m t => .split (bindGlobals ks d x) (bindGlobals ks (d+1) m) (bindGlobals ks (d+2) t)
  | .fam i xs => .fam i (xs.map (bindGlobals ks d))
  | .intro i j xs => .intro i j (xs.map (bindGlobals ks d))
  | .elim i r m bs x => .elim i r (bindGlobals ks d m) (bs.map (bindGlobals ks d)) (bindGlobals ks d x)

/-- `(fun (index _ : ty) => nothing) proof`, inside one such binder for every
other proof that this one names. -/
def World.witness (w : World) (key : String) : Err Expr := do
  let all := w.unspent.reverse
  -- Older proofs come first, and a proof names only older ones.
  let (needs,_) := w.unspent.foldl (fun (acc,want) (k,ty,t) =>
    if !want.contains k then (acc,want) else
    let more := (all.map (·.1)).filter fun j => j != k && (namesAny [j] ty || namesAny [j] t)
    ((k,ty,t)::acc,more ++ want)) (([] : List (String × Expr × Expr)),[key])
  unless (needs.getLast?.map (·.1)) == some key do throw s!"{short key} has no proof"
  let rec nest : List (String × Expr × Expr) → List String → Expr
    | [],_ => .intro "nothing" 0 []
    | (k,ty,t)::rest,ks => .app (.lam .many .index (bindGlobals ks 0 ty) (nest rest (k::ks))) (bindGlobals ks 0 t)
  return nest needs []

/-- The declarations as the kernel audits them: each law checked without
counting is replaced by the constant function that holds its proof. -/
def World.audited (w : World) : Err Env := do
  if w.unspent.isEmpty then return w.env
  let names := w.unspent.map (·.1)
  let env := {w.env with globals := w.env.globals.filter fun e => !names.contains e.name}
  let env ← if (env.families.lookup "nothing").isSome then pure env else declareData env "nothing" ⟨[],[⟨[],[]⟩]⟩
  let held ← names.mapM fun k => return ⟨k,⟨reuse,.fam "nothing" []⟩,.definition (← w.witness k)⟩
  return {env with globals := held ++ env.globals}

def World.audit (w : World) (closed : Bool := true) : Err Unit := do (← w.audited).audit closed

end Surface
