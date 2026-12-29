import Yuta.Kernel.UK2.Moving
import Yuta.Surface.Parse
import Yuta.Kernel.OneContext.Erase
import Yuta.Surface.Kernel
import Yuta.Kernel.UK2.Check
import Yuta.Kernel.UK3.Weaving

/-! Names in scope and the kernel declarations made so far. Everything here
produces kernel terms; nothing here decides whether a term is accepted. -/
namespace Surface
open UK2 UK2.Expr
open YutaUsage (Mode Calls)

/-- The name in the source, without its module and its type arguments. -/
def short (key : String) : String := ((key.splitOn "[").head!.splitOn ".").getLast!

def modeName (m : Mode) : String := ((usages.find? (·.2 == m)).map Prod.fst).getD ""

/-- In full, the text tells different types apart. Otherwise `say` writes a name. -/
partial def TRef.show (full : Bool) (say : String → String := short) : TRef → String
  | .pair b c x y => s!"({part b x}, {part c y})"
  | .fn once m x y => s!"({if once then "type " else ""}({if m == lin then "once " ++ x.show full say else part m x}) -> {y.show full say})"
  | .mk k [] => if full then k else say k
  | .mk k as => (if full then k else say k) ++ "[" ++ ", ".intercalate (as.map (TRef.show full say)) ++ "]"
where
  part (m : Mode) (t : TRef) := (if full then modeName m ++ " " else "") ++ t.show full say

/-- A name in a text that is not finished: only `readTogether` knows what else is there. -/
private def bar := "\u0001"
def between (key : String) : String := bar ++ (key.splitOn "[").head! ++ bar

/-- Texts that are read together, with each name in its short form. One that
would stand for two declarations is written with its module, as in `Queue.State`. -/
def readTogether (ts : List String) : List String :=
  let cut := ts.map fun t => (t.splitOn bar).zipIdx
  let names := (cut.flatten.filterMap fun (x,i) => if i % 2 == 1 then some x else none).eraseDups
  let say := fun x => if names.any fun y => y != x && short y == short x then x else short x
  cut.map fun ps => String.join (ps.map fun (x,i) => if i % 2 == 1 then say x else x)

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
  /-- Keep the source with its references. Recovery may replace the declaration. -/
  source : (d : FnDecl) × Thunk {xs : List String // xs = (Item.fn d).refs} :=
    ⟨decl,Thunk.mk fun _ => ⟨_,rfl⟩⟩
  deriving Inhabited

/-- A known function as conversion sees it. `small` lists, for each parameter,
the constants worth trying when a call has simplified past recognition. -/
structure Shape where
  key : String
  arity : Nat
  body : Expr
  small : List (List Expr) := []
  deriving Inhabited

/-- Why a step was refused. What decides how to go on is a case of its own, and
`said` is only for people. Nothing reads the text of `show`. -/
inductive Refusal where
  | said (text : String)
  /-- `f` calls itself on a value that no recursion here has the result of. -/
  | notSmaller (f : String) (direct : Bool)
  /-- `f` is needed to make `f`, and there is no recursion yet. -/
  | needsItself (f : String)
  /-- The kernel does not take the declaration `f`. -/
  | kernel (f : String) (why : Reason)
  /-- `f` fills a law that functions may use, and does not count its uses. -/
  | uncounted (f : String)
  /-- The kernel does not take the type of `what`, which has no body yet. -/
  | untyped (what : String) (why : Reason)
  /-- The declaration `f` of a part, with what fills its holes in their places. -/
  | unfit (f : String) (why : Reason)
  | at_ (p : Pos) (r : Refusal)
  /-- What fills a hole was refused at the types where it is used. -/
  | filling (what : String) (r : Refusal)
  deriving BEq, Inhabited

private def miscounted (f : String) : String :=
  s!"{f} does not use every value as declared. A 'once' value must be used exactly once, " ++
    "and an 'index' value only in types and laws"

private def refused (f : String) : Reason → String
  | .usage => miscounted f
  | why => s!"{f} was rejected by the kernel: {why.show.take 400}"

def Refusal.show : Refusal → String
  | .said m => m
  | .notSmaller f direct => s!"{f} may call itself only on {if direct then "a direct part" else "a part"} of the value it matches first"
  | .needsItself f => s!"{f} depends on itself"
  | .kernel f why => refused f why
  | .untyped what why => s!"the type of {what} does not hold together here: {why.show.take 400}"
  | .unfit f why => s!"{f} does not fit what fills its holes: {refused f why}"
  | .uncounted f => s!"{f} fills a law that functions may use, so its proof must count every use; {miscounted f}"
  | .at_ p r => s!"{p.show}: {r.show}"
  | .filling what r => s!"what fills {what} does not work at these types: {r.show}"

namespace Refusal

/-- The refusal itself, without where it happened. -/
def core : Refusal → Refusal
  | .at_ _ r | .filling _ r => r.core
  | r => r

/-- No result of a recursion was there. Another recursion may have it. -/
def noResult (r : Refusal) : Bool := r.core matches .notSmaller .. | .needsItself _

/-- Values are not used as declared. -/
def usage (r : Refusal) : Bool := r.core matches .kernel _ .usage | .uncounted _

end Refusal

instance : Coe String Refusal := ⟨.said⟩
instance : MonadLift (Except String) (Except Refusal) := ⟨Except.mapError .said⟩

/-- A reason of the kernel is about something, and `at_` says what. -/
def Reason.about (at_ : Reason → Refusal) (x : Except Reason α) : Except Refusal α := x.mapError at_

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
  /-- What is written here was refused. It is left out, so that the rest can be read. -/
  | wrong (why : Refusal)
  deriving Inhabited

/-- Who may use a single-use value of the context of a hole. -/
inductive Share where
  /-- Not decided yet. -/
  | open_
  | here
  | elsewhere
  /-- This hole or one of these. -/
  | divided (others : List String)
  deriving Inhabited

def Share.show : Share → String
  | .open_ => ""
  | .here => "use it exactly once here"
  | .elsewhere => "used elsewhere; only types and laws may mention it here"
  | .divided others => s!"use it exactly once, here or in {", ".intercalate others}"

/-- Where a single use becomes many, and which local changes checked. -/
inductive Receiver where
  | argument | field | binding
  deriving Inhabited

structure Reused where
  receiver : Receiver
  name : String
  canMatch : Bool
  canOnce : Bool
  deriving Inhabited

def Reused.show (r : Reused) (x : String) : String :=
  let place := match r.receiver with
    | .argument => if r.name == "" then "an argument" else s!"parameter {r.name}"
    | .field => if r.name == "" then "a field" else s!"field {r.name}"
    | .binding => if r.name == "" then "a 'let' binding" else s!"'let' binding {r.name}"
  let fix := match r.canMatch,r.canOnce with
    | true,true => " Use 'match' on the value first or declare " ++ r.name ++ " 'once'."
    | true,false => " Use 'match' on the value first."
    | false,true => s!" Declare {r.name} 'once'."
    | false,false => ""
  s!"a value computed from {x} goes to {place}, which may be used many times.{fix}"

/-- A line of the context of a hole: a name, or a call whose result is there. -/
structure Known where
  head : String
  value : Option String := none
  type : String
  deriving Inhabited

def Known.show (k : Known) : String := s!"{k.head}{(k.value.map (" = " ++ ·)).getD ""}: {k.type}"

structure Hole where
  key : String
  pos : Pos
  kind : Missing
  names : List String
  ctx : Ctx
  goal : Expr
  /-- The declaration that it is in. -/
  law : String := ""
  /-- The goal and the context as text, one line for each name. -/
  asks : Thunk String := ""
  known : Thunk (List Known) := .pure []
  /-- The variables of `ctx` that have a name in the source. -/
  mine : List String := []
  /-- For each single-use variable of `ctx`, who may use it. -/
  budget : List (Nat × Share) := []
  /-- A more specific explanation for a refused term, by context slot. -/
  reused : Thunk (List (Nat × Reused)) := .pure []
  /-- Variables that name a call which waits, each with that call. -/
  calls : List (Expr × Expr) := []
  deriving Inhabited

/-- What the names of a part have become. The others stay as they are. -/
structure Renaming where
  fams : Std.HashMap String String := {}
  consts : Std.HashMap String String := {}
  /-- Types that refer to each other share a family, whose first index tells
  them apart. So a hole that one of them fills gets this index as well. -/
  sorts : Std.HashMap String (List Expr) := {}

def Renaming.name (n : Renaming) (k : String) : String := (n.consts.get? k).getD (n.fams.getD k k)
private def Renaming.map (n : Renaming) : UK3.SigMap := ⟨fun k => n.fams.getD k k,fun k => .global (n.consts.getD k k)⟩

private def Renaming.sorted (n : Renaming) (t : Expr) : Expr := if n.sorts.isEmpty then t else go t
where go : Expr → Expr
  | .pi k b a t => .pi k b (go a) (go t)
  | .lam k b a t => .lam k b (go a) (go t)
  | .app f x => .app (go f) (go x)
  | .sigma b c a t => .sigma b c (go a) (go t)
  | .pack s x y => .pack (go s) (go x) (go y)
  | .split x m t => .split (go x) (go m) (go t)
  | .fam k xs => .fam k (n.sorts.getD k [] ++ xs.map go)
  | .intro k j xs => .intro k j (xs.map go)
  | .elim k p m bs x => .elim k p (go m) (bs.map go) (go x)
  | t => t

def Renaming.act (n : Renaming) (t : Expr) : Expr := n.map.act (n.sorted t)

private def Renaming.moved (n : Renaming) (t : Expr) : Expr :=
  let x := n.sorted t
  if Shared.large x then n.map.act x
  else (Reuse.Names.visit (fun k => n.consts.getD k k) (fun k => n.fams.getD k k) x).getD x

@[csimp] theorem Renaming.act_eq : @Renaming.act = @Renaming.moved := by
  funext n t
  unfold Renaming.moved
  dsimp only
  split
  · rfl
  · rw [Reuse.Names.visit_eq]; rfl

def Renaming.family (n : Renaming) (f : Family) : Family :=
  let field := fun | .stored b => Field.stored {b with ty := n.sorted b.ty} | .child m xs => .child m (xs.map n.sorted)
  ⟨f.indices.map n.act,f.rows.map fun r => n.map.row ⟨r.fields.map field,r.result.map n.sorted⟩⟩

/-- What a place in the source stands for, once its type is known. After the
elaborator nothing reads the short form (`Yuta/Surface/Written.lean`). -/
inductive Short where
  /-- A constructor by its own name, without its module. When it still takes some
  fields, the function of them. -/
  | function (more : Nat)
  /-- A number, by its constructors. -/
  | number (t : Syn)

/-- What a step that fails does. -/
inductive Recovery where
  /-- The declaration is refused. -/
  | stop
  /-- The step is left out as a hole, and the rest is read. -/
  | go
  /-- The same, also for a term that `UK2.infer` refuses in these words. The
  kernel has no other way to say why. -/
  | probe (why : String)
  /-- The kernel has refused the declaration, and is not asked about a proof again. -/
  | told (original : Syn)
  deriving Inhabited

/-- A candidate for an occurrence of a lambda. Slots are in de Bruijn
order, newest first. No local value from the elaborator is trusted. -/
structure LambdaHint where
  owner : String
  pos : Pos
  params : List Param
  body : Syn
  slots : List (Option String)
  term : Expr
  type : Expr

def LambdaHint.rename (h : LambdaHint) (n : Renaming) : LambdaHint :=
  {h with owner := n.name h.owner, term := n.map.act h.term, type := n.map.act h.type}

def FnEntry.sourceOnly (e : FnEntry) : FnEntry := {e with state := .pending}

namespace Names
open Std
abbrev Counts := HashMap String Nat

def countsFrom (cap : Nat) : List String → Counts
  | [] => HashMap.emptyWithCapacity cap
  | x::xs =>
    (countsFrom cap xs).alter x fun n => some (n.getD 0 + 1)

def counts (xs : List String) := countsFrom xs.length xs

def references (fillers : List (String × String)) (owner : String)
    (lookup : String → Option FnEntry) (has : String → Bool) (refs : FnEntry → List String) (k : String) :=
  let spec := (fillers.find? (·.2 == owner)).map (·.1)
  let ours := fun m => m == owner || spec.any fun s => fillers.contains (s,m)
  match lookup k with
  | some e => (refs e).filterMap fun x => do
    let (k,f) ← e.scope.findSome? fun m =>
      let k := m ++ "." ++ bare m x
      (lookup k).map (k,·)
    let m := (k.splitOn ".").head!
    if f.decl.body.isSome then if ours m then some k else none else
      guard (some m == spec)
      fillers.findSome? fun (h,by_) =>
        let k := by_ ++ "." ++ f.decl.name
        if h == m && has k then some k else none
  | none => []

/-- Ignore ownership. A reference to a hole can go to any implementation
whose key ends in the declared name. -/
def possible (get : String → Option FnEntry) (keys : List String) (k : String) :=
  match get k with
  | none => []
  | some e => (Item.fn e.decl).refs.flatMap fun x =>
    match e.scope.findSome? (fun m =>
      let a := m ++ "." ++ bare m x
      (get a).map (a,·)) with
    | none => []
    | some (a,f) => if f.decl.body.isSome then [a] else
        keys.filter fun y => ("." ++ f.decl.name).toList.isSuffixOf y.toList

/-- Guess a postorder, then tie the intervals crossed by back edges.
The result is used only after checking every edge. -/
private def visit (next : String → List String) : Nat → Counts × List String → String → Counts × List String
  | 0, s, _ => s
  | n+1, (seen,order), x =>
    if seen.contains x then (seen,order) else
    let (seen,order) := (next x).foldl (visit next n) (seen.insert x 0,order)
    (seen,x::order)

private def ranks (next : String → List String) (keys : List String) : Counts := Id.run do
  let mut pos : Counts := {}
  let sorted := (keys.foldl (visit next keys.length) ({},[])).2.reverse
  for x in sorted do pos := pos.insert x pos.size
  let mut stop := 0
  let mut start := 0
  let mut rank : Counts := {}
  for x in sorted do
    let i := pos.getD x 0
    if stop < i then start := i
    for y in next x do stop := max stop (pos.getD y 0)
    rank := rank.insert x start
  return rank

def ordered (get : String → Option FnEntry) (keys : List String) : Option Counts := do
  -- Type instances are appended between calls, without a source index.
  guard (!(keys.getLast?.any (·.endsWith "]")))
  let rows := keys.map fun x => (x,possible get keys x)
  let check := fun (rank : Counts) => rows.all fun (x,ys) =>
    ys.all fun y => rank.getD y 0 ≤ rank.getD x 0
  let first := keys.foldl (fun (t : Counts) x => t.insert x t.size) {}
  if check first then return first
  let edges := rows.foldl (fun (t : HashMap String (List String)) (x,ys) => t.insert x ys) {}
  let rank := ranks (edges.getD · []) keys
  guard (check rank)
  return rank

theorem ordered_le {get keys rank} (h : ordered get keys = some rank) :
    ∀ x ∈ keys, ∀ y ∈ possible get keys x, rank.getD y 0 ≤ rank.getD x 0 := by
  unfold ordered at h
  simp [guard] at h
  split at h <;> simp [failure] at h
  split at h
  · cases h; assumption
  split at h <;> simp at h
  subst rank
  assumption

end Names

/-- A lookup hint can only select between provably equal answers. -/
def IndexHint := Quot (fun _ _ : Bool => True)

def sourceIndex (get : String → Option FnEntry) (keys : Thunk (List String)) (indexed := false) :=
  (get,Thunk.mk fun _ => (keys.get.length,Names.counts keys.get),
   Thunk.mk fun _ => Names.ordered get keys.get, (Quot.mk _ indexed : IndexHint))

def sources (xs : List (String × FnEntry)) :=
  sourceIndex (fun k => (xs.lookup k).map FnEntry.sourceOnly) (Thunk.mk fun _ => xs.map Prod.fst)

structure World where
  hints : List LambdaHint := []
  holes : List Hole := []
  env : Env := {}
  types : List (String × DataDecl × List String) := []
  /-- General instances reuse the same declarations across calls to the elaborator. -/
  typeBy : {get // get = fun k : String => types.find? (·.1 == k)} := ⟨_,rfl⟩
  insts : List Inst := []
  fns : List (String × FnEntry) := []
  /-- Function references are independent of the current checking state. -/
  bySource : {get // get = sources fns} := ⟨_,rfl⟩
  /-- Which module fills the holes of a given module. -/
  fillers : List (String × String) := []
  /-- Whether a missing filler leaves an unknown instead of an error. -/
  assume : Bool := false
  /-- Bodies used by conversion, with earlier functions expanded. -/
  defs : List (String × Expr) := []
  /-- Normal bodies under their parameters, used only to print terms. -/
  shapes : Thunk (List Shape) := .pure []
  equalities : List (Expr × String) := []
  /-- When printing for these modules, types they cannot open stay closed. -/
  readers : Option (List String) := none
  /-- The same modules with every hole and every type argument unknown. Each
  type is declared there once, and is the same for all who use the modules. -/
  base : Option World := none
  /-- Types with unknown arguments whose declaration has begun. A type that one
  of them needs, such as `D[Nat]` for a field of `D[T]`, stands for itself. -/
  making : List TRef := []
  recovery : Recovery := .stop
  /-- Why the parts of a body that `leftOut` stands for were left out. -/
  refusal : Refusal := default
  /-- Declarations that no hole could mend, with the reason. -/
  failed : List String := []
  /-- For a filler, the modules that fill nothing, checked with every hole
  unknown, their declarations by name, and what the names of those that were
  taken are here. -/
  rest : Option World := none
  made : Std.HashMap String Made := {}
  taken : Renaming := {}
  /-- The short forms, by where they are written. -/
  shorts : Std.HashMap Pos Short := {}
  /-- For each `rewrite`, by where it is written, a goal that it left as it was.
  One text can be read for several cases or types, so there is none once it has
  changed a goal. -/
  rewrites : Std.HashMap Pos (Option String) := {}
  deriving Inhabited

/-- Reading a signature does not depend on the state of its body. -/
def World.sourceDecl (w : World) (k : String) := (w.fns.lookup k).map FnEntry.decl

private def World.indexedDecl (w : World) (k : String) :=
  (w.bySource.val.1 k).map FnEntry.decl

@[csimp] theorem World.sourceDecl_eq : @World.sourceDecl = @World.indexedDecl := by
  funext w k
  simp only [sourceDecl,indexedDecl,w.bySource.property,sources,sourceIndex]
  cases w.fns.lookup k <;> rfl

def World.firstDecl (w : World) (ms : List String) (x : String) :=
  (ms.findSome? fun m => w.fns.lookup (m ++ "." ++ bare m x)).map FnEntry.decl

private def World.indexedFirst (w : World) (ms : List String) (x : String) :=
  ms.findSome? fun m => w.sourceDecl (m ++ "." ++ bare m x)

@[csimp] theorem World.firstDecl_eq : @World.firstDecl = @World.indexedFirst := by
  funext w ms x
  exact List.map_findSome? ..

theorem World.sameTypes (w : World) (xs) (f : {get // get = fun k : String =>
    List.find? (·.1 == k) (xs : List (String × DataDecl × List String))}) (e : xs = w.types) :
    {w with types := xs, typeBy := f} = w := by
  subst xs
  rw [show f = w.typeBy from Subtype.ext (f.property.trans w.typeBy.property.symm)]
  cases w; rfl

/-- What a reading of the `rewrite` at `p` did. -/
def World.rewrote (w : World) (p : Pos) (idle : Option String) : World :=
  {w with rewrites := w.rewrites.insert p ((w.rewrites.getD p idle).bind fun g => idle.map fun _ => g)}

/-- Take over what `v` found out about places in the source. -/
def World.learn (w v : World) : World :=
  v.rewrites.fold World.rewrote {w with shorts := v.shorts.fold (·.insert) w.shorts}

abbrev M := StateT World (Except Refusal)

/-- For those who only tell why it failed. -/
def World.step (w : World) (x : M α) : Err (α × World) := (x.run w).mapError Refusal.show

def failAt (p : Pos) (why : Refusal) : M α := throw (.at_ p why)

def normal (t : Expr) : M Expr := compute t

/-- Do `x` with another way to go on after a failure. A trial, whose failure
means something, is done with `.stop`. -/
def recovering (r : Recovery) (x : M α) : M α := do
  let was := (← get).recovery
  modify ({· with recovery := r})
  let a ← x
  modify ({· with recovery := was})
  return a

/-- What `x` gives if it is accepted as it stands, or why it is not. The
elaborator has no other way to look at a failure, so it reads a program the same
way whatever `recovery` is. -/
def attempt (x : M α) : M (Except Refusal α) := do
  try .ok <$> recovering .stop x catch m => return .error m

def trial (x : M α) : M (Option α) := return (← attempt x).toOption

section

/-- Expanded forwarding calls pass the first value straight through.
Both the lambda and its argument need one step of fuel. -/
private def forward : Nat → List Val → Expr → E Val
  | n+2,x::g,.app (.lam _ _ _ t) (.var 0) => forward (n+1) (x::x::g) t
  | n,g,t => Val.eval n g t

theorem forward_eq : @Val.eval = @forward := by
  funext n g t
  induction n, g, t using forward.induct with
  | case1 n x g k m a t ih =>
    rw [forward,← ih]
    rfl
  | case2 => rw [forward] <;> assumption

attribute [local csimp] forward_eq

/-- The normal form, written out in at most as many steps as the state allows.
Evaluation shares what it finds; writing the result out does not. -/
def readBriefly : Nat → Nat → Val → StateT Nat E Expr
  | 0,_,_ => throw "too large"
  | n+1,d,v => do
    if (← get) == 0 then throw "too large"
    modify (· - 1)
    Val.readLayer (fun g t => (Val.eval limit g t : E Val)) (readBriefly n) List.mapM List.mapM d v

/-- The normal form, unless it is large. -/
def brief (t : Expr) : Option Expr :=
  let read : StateT Nat E Expr := do readBriefly limit 0 (← (Val.eval limit [] t : E Val))
  (read.run 20000).toOption.map Prod.fst

end

/-- Short names for printing. Keep the same readback budget even when
the result is first requested after more declarations have been added. -/
def Shape.add (key : String) (arity : Nat) (whole ty : Expr)
    (families : List (String × Bool × Family)) (rest : List Shape) : List Shape :=
  match (brief whole).bind (strip arity) with
  | none | some (.var _) | some (.intro ..) => rest
  | some t => ⟨key,arity,t,small ty⟩ :: rest
where
  strip : Nat → Expr → Option Expr
    | 0,t => some t
    | n+1,.lam _ _ _ t => strip n t
    | _,_ => none
  small : Expr → List (List Expr)
    | .pi _ _ (.fam k []) t => ((families.lookup k).elim [] fun (_,f) =>
        f.rows.zipIdx.filterMap fun (r,j) => if r.fields.isEmpty then some (.intro k j []) else none) :: small t
    | .pi _ _ _ t => [] :: small t
    | _ => []

def Shape.delay (key : String) (arity : Nat) (whole ty : Expr)
    (families : List (String × Bool × Family)) (rest : Thunk (List Shape)) :=
  Thunk.mk fun _ => add key arity whole ty families rest.get

theorem Shape.delay_eq (k n t a fs r) :
    (delay k n t a fs r).get = add k n t a fs r.get := rfl

def full (t : Expr) : M Expr := return expand (← get).defs t

def isEq (k : String) : Bool := k.startsWith "="

/-- Remove `n` unused binders below `cut`. -/
def lower (n cut : Nat) : Expr → Expr := mapVars (fun d i => .var (i-n+d)) cut

def anyVar (p : Nat → Bool) (t : Expr) : Bool :=
  mapVars (fun d i => if p i then .univ 0 else .var (i+d)) 0 t != t

def uses (i : Nat) : Expr → Bool := anyVar (· == i)

/-- The free variables of a term, as the bits of a number. -/
def free : Expr → Nat
  | .var i => 1 <<< i
  | .univ _ | .global _ => 0
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t => free a ||| free t >>> 1
  | .app f x => free f ||| free x
  | .pack a x y => free a ||| free x ||| free y
  | .split x m b => free x ||| free m >>> 1 ||| free b >>> 2
  | .fam _ xs | .intro _ _ xs => all xs
  | .elim _ _ m bs x => free m ||| all bs ||| free x
where all : List Expr → Nat
  | [] => 0
  | x::xs => free x ||| all xs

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

mutual
/-- Replace every occurrence of `x`, including under binders. -/
def replace (x y : Expr) (d : Nat) (e : Expr) : Expr :=
  if sameHead e x && e == lift d x then lift d y else
  match e with
  | .pi k b a t => .pi k b (replace x y d a) (replace x y (d+1) t)
  | .lam k b a t => .lam k b (replace x y d a) (replace x y (d+1) t)
  | .sigma b c a t => .sigma b c (replace x y d a) (replace x y (d+1) t)
  | .app f v => .app (replace x y d f) (replace x y d v)
  | .pack a u v => .pack (replace x y d a) (replace x y d u) (replace x y d v)
  | .split v m b => .split (replace x y d v) (replace x y (d+1) m) (replace x y (d+2) b)
  | .fam i vs => .fam i (replaceAll x y d vs)
  | .intro i j vs => .intro i j (replaceAll x y d vs)
  | .elim i r m bs v => .elim i r (replace x y d m) (replaceAll x y d bs) (replace x y d v)
  | t => t
def replaceAll (x y : Expr) (d : Nat) : List Expr → List Expr
  | [] => []
  | e::es => replace x y d e::replaceAll x y d es
end

/-- Replacing a variable is a variable map with one lifted image. -/
private def imageAt (i : Nat) (y : Expr) (d j : Nat) : Expr :=
  if j == i then lift d y else .var (j+d)

private theorem replace_var (i : Nat) (y : Expr) (d : Nat) (e : Expr) :
    replace (.var i) y d e = mapVars (imageAt i y) d e := by
  induction e using Expr.rec (motive_2 := fun es => ∀ d,
      replaceAll (.var i) y d es = es.map (mapVars (imageAt i y) d)) generalizing d with
  | var j =>
    have h : lift d (.var i) = .var (i+d) := by simp [lift, mapVars]
    simp only [replace, sameHead, h, Bool.true_and, beq_iff_eq, Expr.var.injEq, mapVars, imageAt]
    by_cases hj : j < d
    · simp [hj, show j ≠ i+d by omega]
    · simp [hj, Nat.sub_add_cancel (by omega : d ≤ j), show j-d = i ↔ j = i+d by omega]
  | _ => simp only [replace, replaceAll, sameHead, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, mapVars, List.map_nil, List.map_cons, *]

/-- Keep unchanged subtrees and use the shared traversal on large inputs. -/
def replaceFast (x y : Expr) (d : Nat) (e : Expr) : Expr :=
  match x with
  | .var i =>
    -- With an empty index range this only tests the size. Avoid the
    -- callback and intermediate options on small, usually unshared terms.
    if Param.IdleTest.fastVisit 0 0 34 e == 1 then Shared.varsFast (imageAt i y) d e
    else replace x y d e
  | _ => replace x y d e

@[csimp] theorem replace_eq : @replace = @replaceFast := by
  funext x y d e
  cases x <;> try rfl
  simp only [replaceFast, replace_var, Shared.vars_eq, Shared.varsFast_eq, ite_self]

partial def namesFamily (k : String) : Expr → Bool
  | .fam i xs | .intro i _ xs => i == k || xs.any (namesFamily k)
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => namesFamily k a || namesFamily k t
  | .pack a t u | .split a t u => [a,t,u].any (namesFamily k)
  | .elim i _ m bs x => i == k || (m::x::bs).any (namesFamily k)
  | _ => false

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

/-- Whether the types that share a family are told apart by their first index:
a constructor of one of them never builds another. -/
def World.sorted (w : World) : Bool := w.insts.all fun i => match UK2.family w.env i.family with
  | .error _ => true
  | .ok f => f.rows.zipIdx.all fun (row,j) => i.ctors.any (·.2 == j) || (i.sort.zip row.result).any fun
    | (.intro _ a [],.intro _ b []) => a != b
    | _ => false

def World.ctorName (w : World) (k : String) (j : Nat) : String :=
  ((w.insts.filter (·.family == k)).findSome? fun i =>
    (i.ctors.find? (·.2 == j)).map Prod.fst).getD s!"{k}#{j}"

/-- A constructor in a type that has numbers: `least + x₁·s₂·…·sₖ + … + xₖ` for
its fields, where `sᵢ` is how many values the type of `xᵢ` has. -/
structure Numeral where
  name : String
  least : Nat
  /-- The types of the fields, each with the number of its values. -/
  fields : List (Inst × Option Nat)

/-- How many values follow the first field: what one step of it is worth. -/
def Numeral.step (c : Numeral) : Nat := (c.fields.drop 1).foldl (fun n f => n * f.2.getD 0) 1

/-- The numbers of the type `i`, and how many there are (`none`: no end). Its
constructors say where they start, and must share the numbers out without a gap
and without an overlap. Only the first field can go on without an end, since it is
the highest digit, and only the last constructor. -/
partial def World.numbers (w : World) (i : Inst) (above : List String := []) : Option (List Numeral × Option Nat) := do
  guard (!i.opaque_ && i.sort.isEmpty && i.ref.args.isEmpty && !above.contains i.family)
  let d := (← w.types.lookup i.ref.key).1
  let rows := (← w.env.families.lookup i.family).2.rows
  let cs ← i.ctors.mapM fun (c,j) => do
    return (c,← (← (d.ctors.getD []).find? (·.name == c)).least,← rows[j]?)
  let mut next := some 0
  let mut out := []
  for (c,least,r) in cs.mergeSort (·.2.1 ≤ ·.2.1) do
    guard (next == some least)
    let fields ← r.fields.zipIdx.mapM fun (f,at_) => do
      let .fam k ix := (f.binding i.family).ty | none
      -- Going round must count, or no number would be reached.
      if k == i.family then guard (at_ == 0 && least > 0 && ix.isEmpty); return (i,none)
      let f ← w.instOf k ix
      let (_,size) ← w.numbers f (i.family::above)
      guard (size != some 1 && (at_ == 0 || size.isSome))
      return (f,size)
    let c : Numeral := ⟨c,least,fields⟩
    next := match fields.head? with
      | none => some (least+1)
      | some (_,s) => s.map fun s => least + s*c.step
    -- Larger than any use, and slow to calculate with.
    if let some n := next then guard (n.log2 ≤ 1024)
    out := out ++ [c]
  guard !out.isEmpty
  return (out,next)

/-- Take `n` apart: a value for each field, by the numbers of its type. -/
def Numeral.split (c : Numeral) (n : Nat) : List Nat := Id.run do
  let mut n := n - c.least
  let mut out := []
  for (_,s) in (c.fields.drop 1).reverse do
    out := n % s.getD 1 :: out
    n := n / s.getD 1
  return if c.fields.isEmpty then [] else n::out

def usageWord : Mode → String
  | .pass .linear => "once"
  | .pass .reuse => "reuse"
  | .index | .copied => "index"
  | .pass .erased => "erase"
  | .pass _ => "ghost"

/-- The number that `t` is, if its type `i` has numbers. -/
partial def World.numberOf (w : World) (i : Inst) (t : Expr) : Option Nat := do
  let (cs,_) ← w.numbers i
  let rec go (t : Expr) : Option Nat := do
    let .intro _ j xs := t | none
    let c ← cs.find? fun c => i.ctors.any (· == (c.name,j))
    let n ← (xs.zip c.fields).foldlM (init := 0) fun n (x,f,s) => return n * s.getD 1 + (← if f.family == i.family then go x else w.numberOf f x)
    return c.least + n
  go t

private def args (xs : List String) := if xs.isEmpty then "" else "(" ++ ", ".intercalate xs ++ ")"

/-- With `marks`, also how often a function may use its argument, for types that
differ in that alone. `say` writes the names of declarations. -/
partial def World.print (w : World) (names : List String) (t : Expr) (marks := false) (say : String → String := short) : String :=
  let go := (w.print names · marks say)
  let fresh := s!"x{names.length}"
  let under := (w.print (fresh::names) · marks say)
  match t with
  | .var i => names[i]?.getD s!"#{i}"
  | .univ _ => "Type"
  | .global k => say k
  | .fam k xs =>
    if isEq k then
      match xs.reverse with
      | b::a::_ =>
        let side := fun (e : Expr) => match e with
          | .pi .. => s!"({go e})"
          | .fam q _ => if isEq q then s!"({go e})" else go e
          | _ => go e
        s!"{side a} == {side b}"
      | _ => k
    else match w.instOf k xs with
      | some i => i.ref.show false say ++ args ((xs.drop i.sort.length).map go)
      | none => k
  | .intro k j xs =>
    if isEq k then "refl" else
    let number := fun i => ((w.numberOf i t).map toString).getD (w.ctorName k j ++ args (xs.map go))
    let owner := w.insts.find? fun i => i.family == k && i.ctors.any (·.2 == j)
    match w.readers,owner with
    | some mods,some i => if mods.contains i.owner then number i else s!"<{say i.ref.key}>"
    | _,some i => number i
    | _,_ => w.ctorName k j ++ args (xs.map go)
  | _ =>
    let folded := w.shapes.get.findSome? fun f => do
      return say f.key ++ args ((← f.solve t).map go)
    folded.getD <| match t with
      | .pi k m a b => s!"{if k == .once then "type " else ""}({if marks then usageWord m ++ " " else ""}{fresh}: {go a}) -> {under b}"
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
        | none => go f ++ args (xs.map go)
      | .pack _ x y => s!"({go x}, {go y})"
      | .split x _ _ => s!"(open {go x})"
      | .elim _ _ _ _ x => s!"(match {go x} ...)"
      | _ => "?"

/-! Local scope. Variables are kernel terms, so a matched variable can be
replaced by the constructor it turned out to be. -/
/-- How a recursion that keeps the results of all smaller values is read. Its
result for `x` gives what the functions return for `x`, then the same for each
part of `x` that the recursion visits. -/
structure Course where
  routes : List (List Bool)
  /-- The type of the values that this function takes. -/
  sort : Expr
  /-- Whether the parts may have other types as well. -/
  shared : Bool
  /-- How many results a value has, and which one belongs to this function. -/
  count : Nat
  pick : Nat
  deriving Inhabited

structure RecSite where
  fn : String
  /-- Position of the argument that gets smaller. -/
  at_ : Nat
  /-- Original telescope in declaration order, independent of branch binders. -/
  params : List Binder
  /-- Positions that the recursive result still takes. -/
  open_ : List Nat
  part : Expr
  result : Expr
  /-- Set when a part of `part` will do as well. -/
  course : Option Course := none
  /-- Earlier coordinates must still be the values of these enclosing cases. -/
  fixed : List (Nat × Expr) := []
  deriving Inhabited

def RecSite.arity (r : RecSite) := r.params.length

/-- A call that waits for the value of a variable, such as `f(n, _)` with
unknown `n`, spelled out in full. A law speaks of it as the variable `name`,
with `proof : name == call`. -/
structure Waiting where
  name : Expr
  call : Expr
  proof : Expr
  type : Expr
  /-- A `match` in the source asked for the name, so it stays while anything
  inside the call waits. -/
  asked : Bool := false
  deriving Inhabited

/-- Whether a call waits for a variable, or for what fills a hole. The
recursion may return a function, applied to the arguments that change. With
`inside`, the value it takes apart may be the one that waits. -/
def waits (inside := false) : Expr → Bool
  | .elim _ _ _ _ (.var _) => true
  | .elim _ _ _ _ x => inside && waits inside x
  | .app (.var _) _ | .app (.global _) _ => true
  | .app f _ => waits inside f
  | _ => false

/-- Whether the name still stands for an unknown result. Matching the result
puts a constructor there. -/
def Waiting.unknown (w : Waiting) : Bool := w.name matches .var _

/-- How to say things: the name for a call that waits, or the call once its
variable is known, since it can go on then. -/
def Waiting.better (w : Waiting) : Option (Bool × Expr × Expr) :=
  if waits w.asked w.call then some (true,w.call,w.name)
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
  hintOwner : String := ""
  deriving Inhabited

def Scope.mapTerms (s : Scope) (f : Expr → Expr) : Scope :=
  {s with
    vars := s.vars.map fun (x,t) => (x,f t)
    sites := s.sites.map fun r => {r with
      part := f r.part, result := f r.result
      fixed := r.fixed.map fun (q,x) => (q,f x)}
    waiting := s.waiting.map fun w => {w with name := f w.name, call := f w.call, proof := f w.proof, type := f w.type}}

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

def Scope.owner (s : Scope) := if s.inside.isEmpty then s.hintOwner else s.inside

def Scope.still (s : Scope) : Scope := {s with live := false, inside := "", hintOwner := s.owner}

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

def prettyPart (s : Scope) (t : Expr) (marks := false) : M String := do
  let w ← get
  return w.print s.titles (((compute (s.spell t)).toOption).getD t) marks between

def pretty (s : Scope) (t : Expr) : M String := return String.join (readTogether [← prettyPart s t])

/-- Two terms in one message. Types that are different are written so that the
difference is seen. -/
def prettyBoth (s : Scope) (a b : Expr) : M (String × String) := do
  let both := fun marks => return readTogether [← prettyPart s a marks,← prettyPart s b marks]
  let [x,y] ← both false | return ("","")
  if x != y then return (x,y)
  let [x,y] ← both true | return ("","")
  return (x,y)

/-- Whether a term is still unknown because of a hole in a body. -/
partial def unsettled (w : World) : Expr → Bool
  | .global k => w.holes.any fun h => h.key == k && !(h.kind matches .assumed)
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => unsettled w a || unsettled w t
  | .pack a t u | .split a t u => [a,t,u].any (unsettled w)
  | .fam _ xs | .intro _ _ xs => xs.any (unsettled w)
  | .elim _ _ m bs x => (m::x::bs).any (unsettled w)
  | _ => false

def typeOf (s : Scope) (t : Expr) : M Expr := do
  let w ← get
  normal (← full (← readType w.env (expand w.defs) s.ctx t))

/-- Whether a term names a constant with property `p`. -/
def anyGlobal : (String → Bool) → Expr → Bool := UK3.mentions

/-- Laws that only other laws may use. Their mode is `index`: nothing counted
the uses in their proofs, or in the proof that will fill the hole. -/
def World.lawOnly (w : World) : List String :=
  (w.env.globals.filter (·.binding.mode == .index)).map (·.name)

/-- Whether every proof of `t` is as good as any other for a program: an equation
has one proof, and a type without constructors none. -/
def World.silent (w : World) : Expr → Bool
  | .pi _ _ _ t => w.silent t
  | .fam k _ => isEq k || (w.env.families.lookup k).any fun (_,f) => f.rows.isEmpty && !w.env.kernel.open_.contains k
  | _ => false

/-- Why the program `t`, called `what`, cannot run: it has a value from a law,
so it would answer otherwise with another proof. A type in it may name any law:
nothing computes with it. -/
def World.telling (w : World) (what : String) (t : Expr) : Option String :=
  let t := OneContext.Many.erase t
  let found := w.env.globals.find? fun g =>
    (w.fns.lookup (g.name.splitOn "[").head!).any (·.decl.law) && anyGlobal (· == g.name) t && !w.silent g.binding.ty
  found.map fun g => s!"{what} uses the law {short g.name}, which gives a value: another proof could give another one. Only an equation can be used from a law; write {short g.name} with fn to use what it gives"

end Surface
