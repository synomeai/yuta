import Std.Data.HashMap
import Yuta.Surface.Link
import Yuta.Surface.SyntaxEq
import Yuta.Kernel.UK3.Similar
import Yuta.Kernel.OneContext.Erase

/-! Read the source a second time and compare it with what the kernel checked.

The kernel guarantees that the translated laws are proved, not that they are
the laws in the source. So every declaration is read again, directly from its
syntax:

* a type gives the list of its constructors, compared with the kernel family;
* a law or a signature gives a proposition or a type, compared with the
  kernel's;
* a function gives equations, one for each way its matches can go. The
  translated term has to compute to the right side of each one.

Unknown values are fresh constants, not variables, so nothing here moves
between contexts. A stuck match splits the comparison into one for each
constructor. A case that hands a proof of `Z == S(Z)` to `absurd` cannot
happen, so there is nothing to compare in it. A `fn(x) { ... }` that takes `x`
apart has no single equation; it stays a constant that remembers its source,
and is compared at an unknown `x` where the kernel term has a function. Shared with the translation are the parser, which modules a name
may come from, the table of type instances and the kernel's `computeAt`. How it
turns matches, recursion and groups into eliminators is not consulted. -/
namespace Surface.Reread
open UK2 UK2.Expr Surface
open YutaUsage (Mode)

structure View where
  /-- Set only while testing candidates for this declaration instance. -/
  hintKey : Option String := none
  w : World
  all : List Module
  mods : List String
  tps : List (String × TRef) := []
  vars : List (String × Expr × Expr) := []
  law : Bool := false
  /-- What each function name stands for, with its place among the globals. -/
  bodies : UK3.Names.Bodies := fun _ => none

/-- What is known of the unknown values. Reading again after a value was opened
makes the same constants under the same names, so `parts`, which name its
fields, are counted apart. -/
structure Frame where
  env : UK2.Env
  next : Nat := 0
  parts : Nat := 0
  facts : List (Expr × Expr) := []

/-- A `fn(...)` that is compared where the kernel term has a function. `start`
is what was known where it was read. -/
structure Waiting where
  name : String
  view : View
  start : Frame
  pos : Pos
  params : List Param
  body : Syn
  type : Expr

/-- One way through the matches: what the opened values turned out to be. -/
structure Case extends Frame where
  waiting : List Waiting := []

/-- Why a reading stops. A case that is asked for or left out rests on the
functions that waited until then. -/
inductive Stop where
  | wrong (msg : String)
  | open_ (value type : Expr) (waiting : List Waiting)
  /-- What is known in this case is contradictory. -/
  | never (waiting : List Waiting)
  /-- An unknown value does not have this shape. -/
  | impossible

abbrev R := ReaderT View (StateT Case (Except Stop))

def wrong (p : Pos) (m : String) : R α := throw (.wrong s!"{p.show}: {m}")
/-- Every function here is total, by a bound on the nesting. It is far above
what any memory holds, so it never decides anything. -/
def deep : Nat := 2^40
def tooDeep : R α := throw (.wrong "nested too deeply to compare")
def ofE (x : E α) : R α := match x with
  | .ok a => return a
  | .error m => throw (.wrong m)

/-- The body of a branch that does not use its `n` fields, apart from the types
written in it. -/
def ignores : Nat → Expr → Option Expr
  | 0,t => some t
  | n+1,.lam _ _ _ t =>
    let u := subst [.univ 0] t
    if OneContext.Many.erase t == lift 1 (OneContext.Many.erase u) then ignores n u else none
  | _,_ => none

/-- Moving a value along an equation does not change it: a proof without
unknowns always computes to `refl`. So a move along a proof that is still
unknown is dropped, also under a binder (`OneContext.Moves`). A branch that
uses the index of `refl` is not a move and stays. -/
def unmoved (t : Expr) : Expr :=
  match t with
  | .pi k b a t => .pi k b (unmoved a) (unmoved t)
  | .lam k b a t => .lam k b (unmoved a) (unmoved t)
  | .sigma b c a t => .sigma b c (unmoved a) (unmoved t)
  | .app f x => .app (unmoved f) (unmoved x)
  | .pack a x y => .pack (unmoved a) (unmoved x) (unmoved y)
  | .split x m b => .split (unmoved x) (unmoved m) (unmoved b)
  | .fam k xs => .fam k (xs.map unmoved)
  | .intro k j xs => .intro k j (xs.map unmoved)
  | .elim k [fields] m [b] x =>
    match if isEq k && fields.all (!·) then ignores fields.length (unmoved b) else none with
    | some t => t
    | none => .elim k [fields] (unmoved m) [unmoved b] (unmoved x)
  | .elim k r m bs x => .elim k r (unmoved m) (bs.map unmoved) (unmoved x)
  | t => t
termination_by t
decreasing_by all_goals first | (simp_wf; omega) | (have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega)

/-- Use the equations of a case until nothing changes. -/
def settleAt (facts : List (Expr × Expr)) : Nat → Expr → E Expr
  | 0,_ => throw "the equations of a case do not settle"
  | n+1,t => do
    let next ← compute (facts.foldl (fun t (x,y) => replace x y 0 t) t)
    if next == t then return t else settleAt facts n next

/-- The normal form of a term, with every name unfolded and with what is known in the case. -/
def settleIn (defs : List (String × Expr)) (facts : List (Expr × Expr)) (t : Expr) : E Expr := do
  settleAt facts 64 (← compute (unmoved (← compute (expand defs t))))

def settle (t : Expr) : R Expr := do ofE (settleIn (← read).w.defs (← get).facts t)

def known (x : String) (a : Expr) : R Expr := do
  modify fun s => {s with env := {s.env with globals := ⟨x,⟨reuse,a⟩,.external⟩ :: s.env.globals}}
  return .global x

def freshName (n : Nat) : String := "$" ++ toString n
def fresh (a : Expr) : R Expr := do
  let n := (← get).next
  modify fun s => {s with next := n+1}
  known (freshName n) a

def partName (n : Nat) : String := "$part" ++ toString n
/-- A field of a value that was opened. -/
def part (a : Expr) : R Expr := do
  let n := (← get).parts
  modify fun s => {s with parts := n+1}
  known (partName n) a

def waits (t : Expr) : R Bool :=
  return anyGlobal ((← get).waiting.map (·.name)).contains t

/-- Ask for the cases of `v`. The functions that wait are kept for them, so
what is learned of a value with one is known when the case is read again. -/
def openUp (v a : Expr) : R α := do
  if ← waits a then throw (.wrong "a match inside fn(...) cannot be compared in a type; give this function a name")
  throw (.open_ v a (← get).waiting)

/-- This case cannot happen. Everything that was read has its type, a `fn(...)`
too (`lambda`), so no value of an empty type was made. -/
def unreachable : R α := do throw (.never (← get).waiting)

/-- `t` under one new binder that stands for the constant `c`. -/
def bindIn (c t : Expr) : R Expr := do
  if ← waits t then throw (.wrong "a match inside fn(...) cannot be compared in a type; give this function a name")
  return replace (lift 1 c) (.var 0) 0 (lift 1 t)

/-! Types -/

def fillerOf (v : View) (m : String) (has : Module → Bool) : Option Module :=
  v.all.find? fun n => n.of == some m && v.w.fillers.contains (m,n.name) && has n

/-- The declaration that a type name means here, and the key it has after the
holes are filled. -/
def typeNamed (x : String) : R (Option (DataDecl × String)) := do
  let v ← read
  for m in v.mods do
    let some mod := v.all.find? (·.name == m) | continue
    if let some (.data d) := itemOf mod x then
      let by_ := if d.ctors.isSome then none else fillerOf v m fun n => itemOf n x matches some (.data _)
      return some (d,(by_.map (·.name)).getD m ++ "." ++ x)
  return none

/-- Where a function name is declared. -/
def ownerOf (v : View) (x : String) : Option (String × FnDecl) :=
  v.mods.findSome? fun m => (v.all.find? (·.name == m)).bind fun mod =>
    match itemOf mod x with
    | some (.fn d) => some (m,d)
    | _ => none

/-- What a function of `m` is called after the holes are filled. -/
def baseOf (v : View) (x m : String) (d : FnDecl) : String :=
  let by_ := if d.body.isSome then none else fillerOf v m fun n => itemOf n x matches some (.fn _)
  (by_.map (·.name)).getD m ++ "." ++ x

/-- The type that has a constructor of this name. -/
def makerOf (v : View) (c : String) : Option String :=
  v.mods.findSome? fun m => (v.all.find? (·.name == m)).bind fun mod =>
    mod.items.findSome? fun
      | .data d => if (d.ctors.getD []).any (·.name == c) then some (m ++ "." ++ d.name) else none
      | _ => none

/-- A function whose type is known. -/
def doneOf (v : View) (key : String) : Option FnInfo :=
  match v.w.fns.lookup key with
  | some {state := .done f, ..} => some f
  | _ => none

def instNamed (p : Pos) (t : TRef) : R Inst := do
  let some i := (← read).w.insts.find? (·.ref == t) | wrong p s!"{t.show false} was not translated"
  return i

/-- Whether a type, as written here, is information. -/
def refIsInfo (p : Pos) : TRef → R Bool
  | .pair b c x y => return (b == .index || (← refIsInfo p x)) && (c == .index || (← refIsInfo p y))
  | .fn once .. => return !once
  | t => do
    let i ← instNamed p t
    let v ← read
    -- A `type` hole hides that data fills it.
    let hides := fun (m : Module) => match itemOf m (short t.key) with
      | some (.data d) => !d.info && d.ctors.isNone && v.w.fillers.contains (m.name,i.owner)
      | _ => false
    return i.info && (v.mods.contains i.owner || !v.all.any hides)

def isInfo (fuel : Nat) (e : Syn) : R Bool :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match e with
  | .same .. => return true
  | .tuple _ a t => return (← (a.ty.map (isInfo fuel)).getD (return true)) && (← isInfo fuel t)
  | .arrow _ once .. => return !once
  | .call _ f _ => isInfo fuel f
  | .name _ x _ =>
    if let some t := (← read).tps.lookup x then return ← refIsInfo e.pos t
    return ((← typeNamed x).map (·.1.info)).getD false
  | _ => return false

def modeOf (u : Option Mode) (e : Syn) (law : Bool) : R Mode := do
  if let some m := u then return m
  if ← isInfo deep e then return reuse
  return if law then .index else lin

/-- The closed type that an argument in brackets names. -/
def refOf (fuel : Nat) (e : Syn) : R (Option TRef) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  let given := fun (t : Syn) => do
    let some r ← refOf fuel t | wrong t.pos "expected a type"
    return r
  let one := fun (a : Param) (rest : Syn) => do
    let some t := a.ty | wrong a.pos "missing type"
    if rest.dependsOn a.name then wrong a.pos "a type argument depends on a value"
    return (← modeOf a.usage t false,← given t)
  match e with
  | .name _ x ts =>
    if let some t := (← read).tps.lookup x then return some t
    let some (_,key) ← typeNamed x | return none
    return some (.mk key (← ts.mapM given))
  | .tuple _ a t =>
    let (m,x) ← one a t
    return some (.pair m (← modeOf none t false) x (← given t))
  | .arrow p once (a::ps) t =>
    let rest := if ps.isEmpty then t else .arrow p false ps t
    let (m,x) ← one a rest
    let inner ← given rest
    -- After a single-use argument the rest of the function is single-use.
    let tight := fun
      | .fn _ n y z => TRef.fn true n y z
      | t => t
    return some (.fn once m x (if !ps.isEmpty && (once || !YutaUsage.unrestricted m) then tight inner else inner))
  | _ => return none

/-- Equality at the last of `types`, each of which may depend on the values of
the earlier ones: two values of it, and `refl` for a value and itself. -/
def equalityShape (types : List Expr) (last : Expr) : Family :=
  ⟨types ++ [lift 1 last],[⟨types.map fun t => .stored ⟨.index,t⟩,
    ((List.range (types.length-1)).reverse.map fun i => .var (i+1)) ++ [.var 0,.var 0]⟩]⟩

/-- The type `a` as the last one of a row of types, with the values of the earlier
ones: a family after its indices, any other type alone. -/
def rowOf (a : Expr) : R (List Expr × List Expr) := do
  match a with
  | .fam k ix =>
    if ix.any isSort then pure ([],[a]) else
    let f ← ofE (family (← get).env k)
    pure (ix,f.indices ++ [.fam k ((List.range ix.length).reverse.map .var)])
  | _ => pure ([],[a])

/-- The kernel family that means equality at a type: two sides and the single
constructor `refl`, whose sides are the same. -/
def equalityAt (p : Pos) (a : Expr) : R (String × List Expr) := do
  let (ix,types) ← rowOf a
  let some (k,_) := (← get).env.families.reverse.find? fun (k,_,f) => isEq k && f == equalityShape types (types.getLast?.getD default)
    | wrong p "no equality was translated at this type"
  return (k,ix)

/-! Terms -/

def within (vars : List (String × Expr × Expr)) (x : R α) : R α :=
  withReader (fun v => {v with vars := vars ++ v.vars}) x

/-- Independent reading of abbreviated arguments, checked against the syntax rule. -/
def nameOf : Param → String
  | .mk _ _ "" (some (.name _ x [])) => x
  | a => a.name

theorem nameOf_eq (a : Param) : nameOf a = a.asBinder.name := by
  obtain ⟨p,u,n,t⟩ := a
  by_cases h : n = ""
  · subst n
    cases t with
    | none => rfl
    | some t =>
      cases t <;> try rfl
      rename_i xs
      cases xs <;> rfl
  · simp [nameOf, Param.asBinder, h, Param.name]

/-- The answer of `x`, if what it reads is right. -/
def attempt (x : R α) : R (Option α) := do
  try some <$> x catch
    | .wrong _ => pure none
    | s => throw s

/-- The answer of `x`, or that of `y` if what `x` reads is wrong. -/
def orElse (x y : R α) : R α := do
  try x catch
    | .wrong _ => y
    | s => throw s

/-- What `f` makes of those that it accepts. -/
def fitting (xs : List α) (f : α → R β) : R (List β) := do
  match xs with
  | [] => return []
  | x::xs =>
    let r ← attempt (f x)
    return r.toList ++ (← fitting xs f)

/-- Two parts of a program may each have made a function at one type. -/
def distinct : List (Expr × Expr) → List (Expr × Expr) → R (List (Expr × Expr))
  | [],seen => return seen
  | (t,a)::rest,seen => do
    let known ← seen.anyM fun (u,_) => do return (← settle u) == (← settle t)
    distinct rest (if known then seen else seen ++ [(t,a)])

/-- Whether `v` can be opened outside the binder of `c`: a constant that was
there before, at its own type. Any other value may have the type `a` only where
the binder has an argument. -/
def opens (c v a : Expr) : R Bool := do
  match v with
  | .global x =>
    if c == v then pure false else
    match (← get).env.globals.find? fun g => g.name == x && g.source matches .external with
    | some g => pure ((← settle g.binding.ty) == a)
    | none => pure false
  | _ => pure false

/-- The result is checked while the private names are still visible.
    Neither those names nor their external entries escape to the caller.
    The enclosing handler checks an open request with opens in the old case. -/
def leaveBinder (x : R α) : R α := fun v c =>
  match x v c with
  | .ok (r,_) => .ok (r,c)
  | .error (.open_ t a _) => .error (.open_ t a c.waiting)
  | .error e => .error e

/-- A type below the binder of `c`. Check the condition of bindIn before
    restoring the old table, while a reference to a local function is visible. -/
def below (c : Expr) (x : R Expr) : R Expr := do
  try leaveBinder (do
    let t ← x
    if ← waits t then throw (.wrong "a match inside fn(...) cannot be compared in a type; give this function a name")
    return t)
  catch
    | .open_ v a ws => do
      if ← opens c v a then throw (.open_ v a ws)
      throw (.wrong "a match in this type cannot be compared")
    | .never _ => throw (.wrong "absurd cannot be used in a type")
    | s => throw s

/-- The body of a function, outside the binder of `c`. There is none when the
body takes the argument apart. -/
def outside (c : Expr) (x : R (Expr × Expr)) : R (Option Expr) := do
  try leaveBinder (do
    let (b,_) ← x
    let w ← waits b
    pure (if w then none else some b))
  catch
    | .open_ v a ws => do if ← opens c v a then throw (.open_ v a ws) else pure none
    | .never _ => pure none
    | s => throw s

/-- The equality that `a` is: its family, the indices of its type and its two sides. -/
def equation (p : Pos) (m : String) (a : Expr) : R (String × List Expr × Expr × Expr) := do
  let .fam k all ← settle a | wrong p m
  let (true,y::x::ix) := (isEq k,all.reverse) | wrong p m
  let _ ← ofE (family (← get).env k)
  return (k,ix.reverse,x,y)

def waitName (n : Nat) : String := "$fn" ++ toString n

/-- Whether `f` is the `fn(...)` at `p` with the same values for its names. -/
def sameWaiting (p : Pos) (ps : List Param) (body : Syn) (g : Expr) (f : Waiting) : R Bool := do
  let v ← read
  unless f.pos == p && f.view.mods == v.mods && f.view.tps == v.tps do return false
  -- A position alone need not identify a unique subtree. Also compare the
  -- remaining parameters, since called consumes one at a time.
  unless SourceEq.params f.params ps && SourceEq.syn f.body body do return false
  unless (← settle f.type) == (← settle g) do return false
  -- The values that the body uses.
  (body.refs (ps.map nameOf)).allM fun x => do
    match v.vars.lookup x,f.view.vars.lookup x with
    | some (t,a),some (u,b) => return (← settle t) == (← settle u) && (← settle a) == (← settle b)
    | none,none => return true
    | _,_ => return false

/-- A function that waits for its argument. Read again with the same values, it
is the same constant. -/
def later (p : Pos) (ps : List Param) (body : Syn) (g : Expr) : R (Expr × Expr) := do
  let c ← get
  if let some f ← c.waiting.findM? (sameWaiting p ps body g) then return (.global f.name,g)
  let x := waitName c.waiting.length
  let f ← known x g
  let v ← read
  modify fun s => {s with waiting := ⟨x,v,c.toFrame,p,ps,body,g⟩ :: s.waiting}
  return (f,g)

/-! Cases -/

/-- Learn what two equal indices say about unknown values. `none` when they
cannot be equal. -/
def agree (fuel : Nat) (a b : Expr) : R Bool :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  let a ← settle a
  let b ← settle b
  if a == b then return true
  match a,b with
  | .intro _ i xs,.intro _ j ys =>
    if i != j || xs.length != ys.length then return false
    (xs.zip ys).allM fun (x,y) => agree fuel x y
  | .intro ..,_ => modify fun s => {s with facts := s.facts ++ [(b,a)]}; return true
  | _,_ => modify fun s => {s with facts := s.facts ++ [(a,b)]}; return true

/-- New constants for the fields of a constructor, the last one first. -/
def partsOf (k : String) : List Field → List Expr → R (List Expr)
  | [],seen => return seen
  | f::fs,seen => do
    let x ← part (subst seen (f.binding k).ty)
    partsOf k fs (x::seen)

def learn (v t : Expr) : R Unit := modify fun s => {s with facts := s.facts ++ [(v,t)]}

/-- The case where `v`, of the type `k ix`, has constructor `j`. -/
def shapeOf (v : Expr) (k : String) (ix : List Expr) (row : Row) (j : Nat) : R Unit := do
  let seen ← partsOf k row.fields []
  if ← (ix.zip row.result).allM fun (i,r) => agree deep i (subst seen r) then learn v (.intro k j seen.reverse)
  else throw .impossible

/-- Every shape that an unknown value can have, each as its own case. -/
def shapes (v a : Expr) : R (List (R Unit)) := do
  match a with
  | .sigma b c s t =>
    return [do
      let x ← part s
      let y ← part (subst [x] t)
      learn v (.pack (.sigma b c s t) x y)]
  | .fam k ix =>
    let f ← ofE (family (← get).env k)
    let some inst := (← read).w.instOf k ix | throw (.wrong "match on another type")
    if inst.opaque_ then throw (.wrong "match on a type without known constructors")
    return f.rows.zipIdx.filterMap fun (row,j) =>
      if !inst.ctors.any (·.2 == j) then none else some (shapeOf v k ix row j)
  | _ => throw (.wrong "match on another type")

/-- The functions that waited where a value was asked for, known before it is opened. -/
def Case.keep (ws : List Waiting) (c : Case) : Case :=
  let new := ws.take (ws.length - c.waiting.length)
  {c with waiting := ws, env := {c.env with globals := new.map (fun f => ⟨f.name,⟨reuse,f.type⟩,.external⟩) ++ c.env.globals}}

/-- Compare in every case. The state holds what is known about the case, and is
the same afterwards. -/
def everywhere (n : Nat) (x : R Unit) : R Unit := fun v start => do
  match x v start with
  | .ok _ | .error (.never _) => return ((),start)
  | .error (.wrong m) => throw (.wrong m)
  | .error .impossible => throw .impossible
  | .error (.open_ t a ws) =>
    match n with
    | 0 => throw (.wrong "too many nested cases to compare")
    | m+1 =>
      let start' := start.keep ws
      let (cases,_) ← shapes t a v start'
      cases.forM fun shape => match shape v start' with
        | .error .impossible => return
        | .error s => throw s
        | .ok (_,s) => do let _ ← everywhere m x v {s with next := start.next}
      return ((),start)

/-- How many steps to compare by names, before both sides are unfolded. -/
private def steps : Nat := 1000

/-- The term with the values that a case has opened, not computed. -/
def openedAt (facts : List (Expr × Expr)) : Nat → Expr → Expr
  | 0,t => t
  | n+1,t =>
    let next := facts.foldl (fun t (x,y) => replace x y 0 t) t
    if next == t then t else openedAt facts n next

/-- Whether two terms are equal by their names, without unfolding all of them.
Unfolding every name can make a term that no memory holds, so this comes first.
A yes is what full normal forms would say (`UK3.Names.similarTells`); a no says
nothing. -/
def byName (bodies : UK3.Names.Bodies) (l r : Expr) : Bool := (UK3.Names.similar bodies 400 l r steps).1

/-! ### Experimental reading with checked translation hints

There is one scope for all parameters of the lambda. Only its body may
request cases. No unknown introduced here is returned to the caller. -/
namespace Hints

/-- Give the local constants used by the instantiated term to a temporary
kernel context, following dependencies of their types, oldest first. -/
def context (d : Kernel) (env : UK2.Env) (ts : List Expr) : Option Kernel := do
  let mut needed := namesInAll ts []
  let mut locals := []
  for e in env.globals do
    if e.name.startsWith "$" && needed.contains e.name then
      unless e.source == .external do return ← none
      needed := namesIn e.binding.ty needed
      locals := e :: locals
  let mut out := d
  for e in locals do
    if out.level.contains e.name then return ← none
    out ← out.push (.const e.name (.index e.binding.ty) none)
  return out

/-- Use the same typing judgement as the kernel. Resource accounting is
still done on the actual declaration, not on this temporary copy. -/
def typed (d : Kernel) (t a : Expr) : Bool :=
  fixedAt 0 t && fixedAt 0 a &&
    let ok := d.log.tabled.table.2.ready
    let n := d.module.known
    match (OneContext.walk ok n (d.entry a)).sorted ok n.formed,OneContext.walk ok n (d.entry t) with
    | .yes A _ l j,.yes g =>
      match _root_.Param.against ok n.formed (a := A.out) ⟨l,j⟩ g.ans with
      | .isTrue _ => true
      | .isFalse _ => false
    | _,_ => false

def instantiate (h : LambdaHint) (g : Expr) : R Expr := do
  let v ← read
  unless fixedAt h.slots.length h.term && fixedAt h.slots.length h.type &&
      !anyGlobal (·.startsWith "$") h.term && !anyGlobal (·.startsWith "$") h.type do
    wrong h.pos "unbound name in lambda hint"
  let values ← h.slots.zipIdx.mapM fun (slot,i) => do
    if !uses i h.term && !uses i h.type then return Expr.univ 0
    let some x := slot | wrong h.pos s!"unnamed variable {i} in lambda hint"
    let some (u,_) := v.vars.lookup x | wrong h.pos s!"missing capture {x}"
    settle u
  let t := subst values h.term
  let a := subst values h.type
  let expected ← settle g
  let some d := context v.w.env.kernel (← get).env [t,a,expected]
    | wrong h.pos "invalid local context for lambda hint"
  unless typed d t a && (a == expected || (typed d t expected && (← settle a) == expected)) do
    wrong h.pos "ill-typed lambda hint"
  return t

/-- With no waiting names comparison needs just computation and, at
function types, application to a fresh argument. -/
def same : Nat → Expr → Expr → Expr → R Bool
  | 0,_,_,_ => tooDeep
  | n+1,a,t,u => do
    let opened := openedAt ((← get).facts.filter (·.1 matches .global _)) 64
    if byName (← read).bodies (opened t) (opened u) then return true
    if (← settle t) == (← settle u) then return true
    let .pi _ _ x b ← settle a | return false
    let c ← fresh x
    try
      everywhere 256 do
        unless ← same n (subst [c] b) (.app t c) (.app u c) do throw (.wrong "")
      return true
    catch _ => return false

def under (readBody : Expr → R Expr) (p : Pos) : List Param → Expr → Expr → R Unit
  | [],a,t => everywhere 256 do
    let r ← readBody a
    unless ← same deep a t r do wrong p "lambda hint disagrees with the source body"
  | x::xs,a,t => do
    let .pi _ _ b e ← settle a | wrong p "missing lambda parameter"
    let c ← fresh b
    within [(nameOf x,c,b)] (under readBody p xs (subst [c] e) (.app t c))

def verify (readBody : Expr → R Expr) (ps : List Param) (g : Expr) (h : LambdaHint) : R Expr := do
  let t ← instantiate h g
  leaveBinder (under readBody h.pos ps g t)
  return t

/-- Keep the ordinary lambda rule whenever it produces a term. The whole
parameter list belongs to one occurrence, even if a later argument splits. -/
def direct (readBody : Expr → R Expr) (p : Pos) : List Param → Expr → R Expr
  | [],a => readBody a
  | x::xs,a => do
    let .pi k m b e ← settle a | wrong p "missing lambda parameter"
    let c ← fresh b
    let t ← within [(nameOf x,c,b)] (direct readBody p xs (subst [c] e))
    return .lam k m b (← bindIn c t)

def lambda (owner : String) (p : Pos) (ps : List Param) (body : Syn) (g : Expr)
    (readBody : Expr → R Expr) : R (Expr × Expr) := do
  if ps.isEmpty then return (← readBody g,g)
  let first := Expr.global (freshName (← get).next)
  try
    return (← leaveBinder (direct readBody p ps g),g)
  catch
    | .open_ u a ws => do
      if ← opens first u a then throw (.open_ u a ws)
    | .never _ => pure ()
    | s => throw s
  let v ← read
  let candidates := v.w.hints.filter fun h =>
    (h.owner == owner || h.owner.isEmpty) && h.pos == p &&
    SourceEq.syn ((Syn.lam p h.params h.body).written (v.w.shorts.get? ·)) (.lam p ps body)
  let h::hs := candidates | wrong p s!"missing lambda hint for {owner}"
  let tryOne := verify readBody ps g
  let t ← hs.foldl (fun prev h => orElse prev (tryOne h)) (tryOne h)
  return (t,g)
end Hints

/-! Reading -/

mutual
def type (fuel : Nat) (e : Syn) : R Expr :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  try written fuel e catch
    | .never _ => wrong e.pos "absurd cannot be used in a type"
    | s => throw s

def written (fuel : Nat) (e : Syn) : R Expr :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match e with
  | .same p a b =>
    let (x,y,t) ← orElse (do let (x,t) ← term fuel a none; return (x,← check fuel b t,t))
      (do let (y,t) ← term fuel b none; return (← check fuel a t,y,t))
    let t ← settle t
    let (k,ix) ← equalityAt p t
    return .fam k (ix ++ [x,y])
  | .arrow _ once ps t => params fuel ps (← read).law once fun _ => type fuel t
  | .tuple p a t =>
    let some b := a.ty | wrong p "missing type"
    let x ← type fuel b
    let m ← modeOf a.usage b false
    let c ← fresh x
    let y ← below c (within [(a.name,c,x)] (type fuel t))
    return .sigma m (← within [(a.name,c,x)] (modeOf none t false)) x (← bindIn c y)
  | .call p f xs =>
    let some r ← refOf deep f | wrong p "expected a type"
    family_ fuel p r xs
  | .name p .. =>
    let some r ← refOf deep e | wrong p "expected a type"
    family_ fuel p r []
  | _ => wrong e.pos "expected a type"

def family_ (fuel : Nat) (p : Pos) (r : TRef) (xs : List Syn) : R Expr :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  if !r.named && !xs.isEmpty then wrong p "too many indices" else
  match r with
  | .pair b c x y => return .sigma b c (← family_ fuel p x []) (lift 1 (← family_ fuel p y []))
  | .fn once m x y => return .pi (if once then .once else .many) m (← family_ fuel p x []) (lift 1 (← family_ fuel p y []))
  | .mk .. =>
  let i ← instNamed p r
  let f ← ofE (family (← get).env i.family)
  return .fam i.family (← indices fuel p (f.indices.drop i.sort.length) xs i.sort)

/-- The indices of a family, each at its type under the earlier ones. -/
def indices (fuel : Nat) (p : Pos) (as : List Expr) (xs : List Syn) (done : List Expr) : R (List Expr) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match as,xs with
  | [],[] => return done
  | a::as,x::xs => indices fuel p as xs (done ++ [← check fuel x (subst done.reverse a)])
  | [],_ => wrong p "too many indices"
  | _,[] => wrong p "missing index"

/-- The value of a source term that must have the type `a`. -/
def check (fuel : Nat) (e : Syn) (a : Expr) : R Expr :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  let (t,b) ← term fuel e (some a)
  unless b == a do
    unless (← settle b) == (← settle a) do wrong e.pos "a value of another type"
  return t

/-- The first arm that takes `v`. A recursion goes by cases even where its first
arm takes everything (`split`). -/
def armsOf (fuel : Nat) (p : Pos) (same : List (String × Expr × Expr)) (v a : Expr) (split : Bool) (want : Option Expr) :
    List (Pat × Syn) → R (Expr × Expr) :=
  match fuel with
  | 0 => fun _ => tooDeep
  | fuel+1 => fun
  | (q,b)::arms => do
    let some vars ← bindPat fuel q v a | armsOf fuel p same v a split want arms
    if split && (q matches .var .. | .wild _) then
      if let .fam k ix ← settle a then
        let v ← reached fuel v
        if !(v matches .intro ..) then openUp v (.fam k ix)
    within (vars ++ same) (term fuel b want)
  | [] => do
    if let .fam k ix ← settle a then
      if let some i := (← read).w.instOf k ix then
        if !i.opaque_ && (← ofE (family (← get).env k)).rows.isEmpty then unreachable
    wrong p "no case fits this value"

/-- A function type, from its parameters as written. -/
def params (fuel : Nat) (ps : List Param) (law once : Bool) (out : List Expr → R Expr) (seen : List Expr := []) : R Expr :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match ps with
  | [] => out seen
  | a::ps =>
    let some t := a.ty | wrong a.pos "missing type"
    let x ← type fuel t
    let m ← modeOf a.usage t law
    let c ← fresh x
    let rest ← below c (within [(a.name,c,x)] (params fuel ps law (once || !YutaUsage.unrestricted m) out (seen ++ [c])))
    return .pi (if once then .once else .many) m x (← bindIn c rest)

/-- The value and the type of a source term. A match that depends on an
unknown value stops here and asks for the cases of that value. -/
def term (fuel : Nat) (e : Syn) (want : Option Expr) : R (Expr × Expr) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match e with
  | .name p x ts =>
    if let some r := local_ (← read).vars x ts then return r
    if x == "refl" && ts.isEmpty then
      let some g := want | wrong p "refl"
      let (k,ix,x,y) ← equation p "refl" g
      unless x == y do wrong p "refl between different values"
      return (.intro k 0 (ix ++ [x]),g)
    if isUpper x then return ← build fuel p x [] want
    function fuel p x ts [] want
  | .call p (.name q x ts) xs =>
    if let some (f,a) := local_ (← read).vars x ts then return ← apply fuel p f a xs
    if special "absurd" x ts xs then
      let [x] := xs | wrong p "absurd needs an equation"
      let (_,_,.intro _ i _,.intro _ j _) ← equation p "absurd needs an equation" (← term fuel x none).2 | wrong p "absurd needs two constructors"
      if i == j then wrong p "absurd needs two different constructors"
      return ← unreachable
    if isUpper x then return ← build fuel q x xs want
    function fuel q x ts xs want
  | .call p f xs =>
    let (f,a) ← term fuel f none
    apply fuel p f a xs
  | .bind _ _ q t x b =>
    let (v,a) ← match t with
      | some t => do
        let a ← type fuel t
        pure (← check fuel x a,a)
      | none => term fuel x none
    let some vars ← bindPat fuel q v a | wrong q.pos "the pattern does not fit"
    within vars (term fuel b want)
  | .cases p x eq arms =>
    let (v,a) ← term fuel x none
    let same ← if eq == "" then pure [] else do
      let v ← settle v
      let (k,ix) ← equalityAt p (← settle a)
      pure [(eq,Expr.intro k 0 (ix ++ [v]),Expr.fam k (ix ++ [v,v]))]
    armsOf fuel p same v a (arms.any (·.1 matches .ctor ..)) want arms
  | .lam p ps body =>
    let some g := want | wrong p "a function needs a type here"
    if let some key := (← read).hintKey then
      Hints.lambda key p ps body g (check fuel body)
    else lambda fuel p ps body g
  | .tuple p a b =>
    let some x := a.ty | wrong p "pair"
    match want with
    | some g =>
      let .sigma c d s t ← settle g | wrong p "a pair of another type"
      let u ← check fuel x s
      let v ← check fuel b (subst [u] t)
      return (.pack (.sigma c d s t) u v,g)
    | none =>
      let (u,s) ← term fuel x none
      let (v,t) ← term fuel b none
      let known := (← read).w.env.data
      let mode := fun a => do return if shareShape known (← settle a) then reuse else lin
      let g := Expr.sigma (← mode s) (← mode t) s (lift 1 t)
      return (.pack g u v,g)
  | .rewrite p back e b => do
    let some g := want | wrong p "a rewrite needs a type here"
    let (_,_,x,y) ← equation p "rewrite needs an equation" (← term fuel e none).2
    let (x,y) := if back then (y,x) else (x,y)
    return (← check fuel b (replace x y 0 (← settle g)),g)
  | _ => wrong e.pos "expected a value"

def lambda (fuel : Nat) (p : Pos) (ps : List Param) (body : Syn) (g : Expr) : R (Expr × Expr) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match ps with
  | [] => return (← check fuel body g,g)
  | a::rest =>
    let .pi k m x t ← settle g | wrong p "a function of another type"
    let c ← fresh x
    match ← outside c (within [(nameOf a,c,x)] (lambda fuel p rest body (subst [c] t))) with
    | some b => return (.lam k m x (← bindIn c b),g)
    | none =>
      -- A function that waits is a value like any other, as its body has its
      -- type in every case.
      everywhere 256 (discard <| within [(nameOf a,c,x)] (lambda fuel p rest body (subst [c] t)))
      later p ps body g

def apply (fuel : Nat) (p : Pos) (f a : Expr) (xs : List Syn) : R (Expr × Expr) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match xs with
  | [] => return (f,a)
  | x::xs =>
    let .pi _ _ d t ← settle a | wrong p "too many arguments"
    let (v,b) ← term fuel x (some d)
    unless (← settle b) == (← settle d) do wrong x.pos "an argument of another type"
    apply fuel p (.app f v) (subst [v] t) xs

/-- A constructor, by the type it is expected to build. -/
def build (fuel : Nat) (p : Pos) (c : String) (xs : List Syn) (want : Option Expr) : R (Expr × Expr) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  let v ← read
  match want with
    | some g => do
      let .fam k ix ← settle g | wrong p s!"{c} builds another type"
      let some i := v.w.instOf k ix | wrong p s!"{c} builds another type"
      buildIn fuel p c xs i
    | none => do
      let some key := makerOf v c | wrong p s!"unknown constructor {c}"
      -- Type parameters are the ones that fit the fields.
      match ← fitting (v.w.insts.filter (·.ref.key == key)) (buildIn fuel p c xs) with
      | [r] => return r
      | [] => wrong p s!"{c} was not translated for these fields"
      | _ => wrong p s!"the type of {c} is not clear here"

def buildIn (fuel : Nat) (p : Pos) (c : String) (xs : List Syn) (inst : Inst) : R (Expr × Expr) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  let some (_,j) := inst.ctors.find? (·.1 == c) | wrong p s!"{c} builds another type"
  let some row := (← ofE (family (← get).env inst.family)).rows[j]? | wrong p "missing constructor"
  unless row.fields.length == xs.length do wrong p "field count"
  let seen ← fields fuel inst.family row.fields xs []
  return (.intro inst.family j seen.reverse,.fam inst.family (row.result.map (subst seen)))

/-- The fields of a constructor of `k`, the last one first. -/
def fields (fuel : Nat) (k : String) (fs : List Field) (xs : List Syn) (seen : List Expr) : R (List Expr) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match fs,xs with
  | f::fs,x::xs => fields fuel k fs xs ((← check fuel x (subst seen (f.binding k).ty))::seen)
  | _,_ => return seen

/-- A declared function, after the holes are filled. Type parameters that
were left out are the ones that fit. -/
def function (fuel : Nat) (p : Pos) (x : String) (ts : List Syn) (xs : List Syn) (want : Option Expr) :
    R (Expr × Expr) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  if special "inject" x ts xs then wrong p s!"{x} cannot be compared here; give this proof a law of its own" else
  let v ← read
  let some (m,d) := ownerOf v x | wrong p s!"unknown name {x}"
  let base := baseOf v x m d
  let call := fun (f : FnInfo) => do
    let head := Expr.global f.key
    apply fuel p head f.ty xs
  if d.tparams.isEmpty then
    let some f := doneOf v base | wrong p s!"{x} was not translated"
    return ← call f
  let given ← ts.mapM fun t => do
    let some r ← refOf deep t | wrong t.pos "expected a type"
    return r
  let keys := v.w.fns.filterMap fun (k,(e : FnEntry)) =>
    if k.startsWith (base ++ "[") && (ts.isEmpty || e.tps.map (·.2) == given) then some k else none
  let fits ← fitting (keys.filterMap (doneOf v)) fun f => do
    let (t,a) ← call f
    if let some g := want then unless (← settle a) == (← settle g) do wrong p "a call of another type"
    return (t,a)
  match ← distinct fits [] with
  | [r] => return r
  | [] => wrong p s!"{x} was not translated for these arguments"
  | _ => wrong p s!"the type parameters of {x} are not clear here"

/-- The source of a waiting function, at the argument `x`. -/
def called (fuel : Nat) (f : Waiting) (x : Expr) : R Expr :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  let a::ps := f.params | throw (.wrong "fn")
  let .pi _ _ d t ← settle f.type | throw (.wrong "fn")
  let (r,_) ← withReader (fun _ => f.view) (within [(nameOf a,x,d)] (lambda fuel f.pos ps f.body (subst [x] t)))
  return r

/-- `r` after the call of a waiting function that it is stuck on. -/
def goesOn (fuel : Nat) (r : Expr) : R (Option Expr) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match r with
  | .app g y => do
    if let .global k := g then
      if let some f := (← get).waiting.find? (·.name == k) then return some (← called fuel f y)
    return (← goesOn fuel g).map (.app · y)
  | .elim k i m bs x => do return (← goesOn fuel x).map (.elim k i m bs ·)
  | .split x m b => do return (← goesOn fuel x).map (.split · m b)
  | _ => return none

/-- A value that is taken apart. A function that waits is called where the
value is stuck on it. -/
def reached (fuel : Nat) (v : Expr) : R Expr :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  let v ← settle v
  unless ← waits v do return v
  let some v ← goesOn fuel v | return v
  reached fuel v

/-- The names a pattern gives to the parts of a value, or `none` when the
value has another shape. An unknown value is opened first. -/
def bindPat (fuel : Nat) (q : Pat) (v a : Expr) : R (Option (List (String × Expr × Expr))) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match q with
  | .wild _ => return some []
  | .var _ x => return some [(x,v,a)]
  | .tuple p l r =>
    let .sigma _ _ s t ← settle a | wrong p "a pair pattern for another type"
    let v ← reached fuel v
    let .pack _ x y := v | openUp v (← settle a)
    let some xs ← bindPat fuel l x s | return none
    let some ys ← bindPat fuel r y (subst [x] t) | return none
    return some (ys ++ xs)
  | .ctor p c args =>
    let .fam k ix ← settle a | wrong p "a constructor pattern for another type"
    let some inst := (← read).w.instOf k ix | wrong p "a constructor pattern for another type"
    let some (_,j) := inst.ctors.find? (·.1 == c) | wrong p s!"{c} builds another type"
    let v ← reached fuel v
    let .intro _ i xs := v | openUp v (.fam k ix)
    if i != j then return none
    let some row := (← ofE (family (← get).env k)).rows[j]? | wrong p "missing constructor"
    unless args.length == xs.length && row.fields.length == xs.length do wrong p "field count"
    bindAll fuel k args xs row.fields []

/-- The patterns of the fields of a constructor of `k`. -/
def bindAll (fuel : Nat) (k : String) (qs : List Pat) (xs : List Expr) (fs : List Field) (seen : List Expr) :
    R (Option (List (String × Expr × Expr))) :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  match qs,xs,fs with
  | q::qs,x::xs,f::fs =>
    let some here ← bindPat fuel q x (subst seen (f.binding k).ty) | return none
    let some more ← bindAll fuel k qs xs fs (x::seen) | return none
    return some (more ++ here)
  | _,_,_ => return some []
end

/-! Comparing -/

/-- `t` with `f` of the value that it is stuck on, if `f` gives one. -/
def stuckOn (f : Expr → R (Option Expr)) : Expr → R (Option Expr)
  | .app g y => do return (← stuckOn f g).map (.app · y)
  | .elim k i m bs x => do
    if let some x ← stuckOn f x then return some (.elim k i m bs x)
    return (← f x).map (.elim k i m bs ·)
  | .split x m b => do
    if let some x ← stuckOn f x then return some (.split x m b)
    return (← f x).map (.split · m b)
  | _ => return none

/-- Whether the kernel term `l` computes to the source term `r`. Only `r`, and what
was opened, can have waiting functions in it. Then this goes as `UK3.Names.similar` does, from
head form to head form, and a waiting function is one more name to unfold. -/
def equal (fuel : Nat) (l r : Expr) : R Bool :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  let bodies := (← read).bodies
  let opened := openedAt ((← get).facts.filter (·.1 matches .global _)) 64
  let (l,r) := (opened l,opened r)
  if byName bodies l r then return true
  let asked ← (← get).facts.filterM fun (v,_) => waits v
  unless (← waits r) || !asked.isEmpty do return (← settle l) == (← settle r)
  if let .global k := r then
    if let some f := (← get).waiting.find? (·.name == k) then
      let .pi _ _ d _ ← settle f.type | return false
      let c ← fresh d
      return ← holds do equal fuel (.app l c) (← called deep f c)
  let head := UK3.Names.weak UK3.Names.none_ deep
  let (l,r) := (head l,head r)
  let all := fun (xs ys : List Expr) => do
    return xs.length == ys.length && (← (xs.zip ys).allM fun (x,y) => equal fuel x y)
  let under := fun (a x y : Expr) => do
    let c ← fresh a
    holds (equal fuel (subst [c] x) (subst [c] y))
  match l,r with
  -- These are equal when their parts are.
  | .lam k b a t,.lam j c x y | .pi k b a t,.pi j c x y =>
    return k == j && b == c && (← equal fuel a x) && (← under a t y)
  | .fam k xs,.fam j ys => return k == j && (← all xs ys)
  | .intro k i xs,.intro j n ys => return k == j && i == n && (← all xs ys)
  | .pack a x y,.pack b u v => return (← equal fuel a b) && (← all [x,y] [u,v])
  | _,_ => pure ()
  -- These may be equal in another way too.
  if ← match l,r with
    | .elim k i m bs x,.elim j n o cs y => if k == j && i == n then holds (all (m::x::bs) (o::y::cs)) else pure false
    | .app f x,.app g y => holds (all [f,x] [g,y])
    | _,_ => pure false
  then return true
  let age := UK3.Names.age bodies
  let reveal := UK3.Names.reveal bodies
  match age l,age r with
  | some i,some j => equal fuel (if j ≤ i then reveal l else l) (if i ≤ j then reveal r else r)
  | some _,none => equal fuel (reveal l) r
  | none,some _ => equal fuel l (reveal r)
  | none,none =>
    if let some r ← goesOn deep r then return ← equal fuel l r
    -- What is known of values that are not constants needs normal forms.
    let (x,y) := (← settle l,← settle r)
    unless x == l && y == r do return ← equal fuel x y
    -- A value with a waiting function that was opened, as the kernel writes it.
    let known := fun s => do
      let some (_,t) ← asked.findM? fun (v,_) => equal fuel s v | return none
      return some t
    let some l ← stuckOn known l | return false
    equal fuel l r
where
  /-- In every case. An impossible case of `x` ends here, not in the caller. -/
  holds (x : R Bool) : R Bool := do
    try
      everywhere 256 do unless ← x do throw (.wrong "")
      pure true
    catch _ => pure false

/-- Compare two terms of type `a`, functions at an unknown argument. -/
def equalAt (fuel : Nat) (a l r : Expr) : R Bool :=
  match fuel with
  | 0 => tooDeep
  | fuel+1 => do
  if ← equal deep l r then return true
  match ← settle a with
  | .pi _ _ x t =>
    let c ← fresh x
    -- A case about this argument belongs to this comparison. Replaying
    -- the caller could give its name to a different binder.
    equal.holds (equalAt fuel (subst [c] t) (.app l c) (.app r c))
  | _ => return false

/-- Whether the kernel term `t` of the type `a` is what `body` says in this case. -/
def sameBody (p : Pos) (name : String) (body : Syn) (a t : Expr) : R Unit := do
  let r ← check deep body a
  unless ← equalAt deep a t r do
    wrong p s!"{name} was translated to something else:\n  source {(← read).w.print [] (← settle r)}\n  kernel {(← read).w.print [] (← settle t)}"

/-- Several families may mean the same equality. -/
private def oneEquality (env : UK2.Env) (t : Expr) : Expr :=
  let eqs := env.families.reverse.filter (isEq ·.1)
  (⟨fun k => ((eqs.filterMap fun (k,_,f) => (eqs.find? (·.2.2 == f)).map fun (j,_) => (k,j)).lookup k).getD k,.global⟩ : UK3.SigMap).act t

private def sameType (a b : Expr) : R Bool := do
  let env := (← get).env
  return oneEquality env (← settle a) == oneEquality env (← settle b)

private def pretty (t : Expr) : R String := do
  return (← read).w.print [] ((← settle t))

/-- Compare a type and its constructors with the kernel family. -/
private def data (i : Inst) (d : DataDecl) : R Unit := do
  let f ← ofE (family (← get).env i.family)
  let group := (← read).w.insts.filter (·.family == i.family)
  let tags := group.flatMap fun j => j.ctors.map (·.2)
  unless tags.eraseDups.length == tags.length && tags.length == f.rows.length &&
      (group.map (·.sort)).eraseDups.length == group.length do
    wrong d.pos s!"{d.name} does not have the constructors in the source"
  let ctors := d.ctors.getD []
  unless ctors.map (·.name) == i.ctors.map (·.1) do wrong d.pos s!"{d.name} has other constructors"
  -- Index types, each under the earlier ones.
  let rec indices : List Param → List Expr → R Unit
    | [],seen => unless seen.length == f.indices.length do wrong d.pos s!"{d.name} has other indices"
    | a::ps,seen => do
      let some t := a.ty | wrong a.pos "missing type"
      let x ← type deep t
      let some y := f.indices[seen.length]? | wrong a.pos "too many indices"
      unless ← sameType x (subst seen.reverse y) do wrong a.pos s!"{a.name} has another type"
      let c ← fresh x
      within [(a.name,c,x)] (indices ps (seen ++ [c]))
  indices d.indices i.sort
  for (c,(_,j)) in ctors.zip i.ctors do
    let some row := f.rows[j]? | wrong c.pos "missing constructor"
    unless row.fields.length == c.fields.length do wrong c.pos s!"{c.name} has another number of fields"
    let rec fields : List (Param × Field) → List Expr → R Unit
      | [],seen => do
        let made ← match c.result with
          | some r => type deep r
          | none => pure (.fam i.family i.sort)
        unless ← sameType made (.fam i.family (row.result.map (subst seen))) do
          wrong c.pos s!"{c.name} builds another type"
      | (a,g)::rest,seen => do
        let some t := a.ty | wrong a.pos "missing type"
        let x ← type deep t
        let b := g.binding i.family
        unless (← sameType x (subst seen b.ty)) && b.mode == (← modeOf a.usage t false) do
          wrong a.pos s!"a field of {c.name} differs from its source"
        let v ← fresh x
        within [(a.name,v,x)] (fields rest (v::seen))
    fields (c.fields.zip row.fields) []

private def alike (p : Pos) (source kernel : Expr) : R Unit := do
  let one := oneEquality (← get).env
  unless ← equal deep (one (← settle kernel)) (one (← settle source)) do
    wrong p s!"translated to something else:\n  source {← pretty source}\n  kernel {← pretty kernel}"

/-- Whether the values of a type are proofs of equations and nothing else. -/
def proofOnly : Expr → Bool
  | .fam k _ => isEq k
  | .pi _ _ _ t => proofOnly t
  | .sigma _ _ a t => proofOnly a && proofOnly t
  | _ => false

/-- Whether the reader can read the body of a law. There is no reading of
`inject(e)`. -/
def readable (d : FnDecl) : Bool := !((d.body.map (·.refs (d.params.map nameOf))).getD []).contains "inject"

/-- The bodies of the functions, and of the laws that they take a value from: what
such a law returns is part of what the function computes. The cases of a law
have names of their own. A law that the reader cannot read stays an unknown
value, so its body is not compared. -/
def running (w : World) : List (String × Expr) :=
  let told := w.fns.filterMap fun (k,(e : FnEntry)) => match e.state with
    | .done f => if f.law && readable e.decl && !((compute (expand w.defs f.ty)).toOption.any proofOnly) then some k else none
    | _ => none
  let part := fun (l x : String) => x == l || x.startsWith (l ++ ".case ")
  let used := if told.isEmpty then [] else w.env.globals.foldl (fun used g =>
    match g.source with
    | .definition t =>
      if (w.defs.lookup g.name).isSome || used.any (part · g.name) then
        used ++ told.filter fun l => !used.contains l && anyGlobal (part l) t
      else used
    | _ => used) []
  if used.isEmpty then w.defs else w.env.globals.foldr (fun g defs => match g.source with
    | .definition t => if used.any (part · g.name) then (g.name,expand defs t)::defs else defs
    | _ => defs) w.defs

/-- Compare the kernel term `t` of the type `a` with `body`, below the names of its parameters. -/
def enter (p : Pos) (name : String) (own : View) (body : Syn) : List String → Expr → Expr → List (String × Expr × Expr) → R Unit
  | [],a,t,vars => withReader (fun _ => {own with vars}) (everywhere 256 (sameBody p name body a t))
  | x::xs,a,t,vars => do
    let .pi _ _ b e ← settle a | wrong p "missing parameter"
    let c ← fresh b
    enter p name own body xs (subst [c] e) (.app t c) ((x,c,b)::vars)

/-- What the kernel has checked is the entry, not our own record `f` of it. -/
private def recorded (f : FnInfo) (d : FnDecl) : R Expr := do
  let some entry := (← get).env.globals.find? (·.name == f.key) | wrong d.pos s!"{d.name} was not checked"
  unless (← settle entry.binding.ty) == (← settle f.ty) && (d.body.isNone || entry.source matches .definition _) do
    wrong d.pos s!"{d.name} was checked at another type"
  return entry.binding.ty

/-- Compare the type of a declaration, then the equations of its body.
`says` is the declaration that gives the types: the hole, if there is one. -/
private def declaration (f : FnInfo) (says d : FnDecl) (own : View) : R Unit := do
  let some out := says.out | wrong says.pos "missing type"
  let start ← get
  let checked ← recorded f d
  -- Binder by binder, so that a match in a type can depend on each of them.
  let rec says_ (fuel : Nat) (ps : List Param) (once : Bool) (out : Syn) (a : Expr) : R Unit :=
    match fuel with
    | 0 => tooDeep
    | fuel+1 => do
    match ps,out with
    | [],.arrow _ once ps out => says_ fuel ps once out a
    | [],.tuple p b out =>
      let some t := b.ty | wrong p "missing type"
      let .sigma m n x e ← settle a | alike p (← type deep (.tuple p b out)) a
      says_ fuel [] false t x
      let c ← fresh x
      within [(b.name,c,x)] do
        unless m == (← modeOf b.usage t false) && n == (← modeOf none out false) do
          wrong p s!"a pair in {d.name} is used differently"
        says_ fuel [] false out (subst [c] e)
    | [],_ => alike out.pos (← type deep out) a
    | b::ps,_ =>
      let some t := b.ty | wrong b.pos "missing type"
      let m ← modeOf b.usage t says.law
      let .pi k n x e ← settle a | wrong d.pos s!"{d.name} has fewer parameters"
      says_ fuel [] false t x
      unless k == (if once then .once else .many) && n == m do wrong b.pos s!"{b.name} is used differently"
      let c ← fresh x
      within [(b.name,c,x)] (says_ fuel ps (once || !YutaUsage.unrestricted m) out (subst [c] e))
  everywhere 256 do
    says_ deep says.params false out checked
  let some body := d.body | return
  let some whole := (← read).w.defs.lookup f.key | if says.law then return else wrong d.pos s!"{d.name} has no translation"
  -- What runs has every name unfolded. Where the entry says the same, its name will do.
  let whole := if (own.bodies f.key).isSome then .global f.key else whole
  let names := d.params.map nameOf
  set start
  enter d.pos d.name own body names f.ty whole []

/-- The checked bodies of the functions, the oldest numbered lowest: only those
that are what runs once every name in them is unfolded. -/
private def bodiesOf (w : World) : Std.HashMap String (Thunk (Option (Nat × Expr))) :=
  let defs := Std.HashMap.ofList w.defs
  w.env.globals.reverse.zipIdx.foldl (fun m (e,i) =>
    match e.source, defs[e.name]? with
    | .definition t, some u => m.insert e.name (.mk fun _ => if expand w.defs t == u then some (i,t) else none)
    | _, _ => m) {}

/-- What of a world is read. -/
structure Reading where
  /-- Whether everything in the source has to be there. -/
  whole : Bool := true
  /-- Functions that were read already. Only the record of them is compared. -/
  done : Std.HashSet String := {}
  /-- The modules whose declarations are read. -/
  of : Option (List String) := none

/-- Experimental switch for the command line and differential tests. -/
def useLambdaHints := false

/-- Read modules again and compare them with the world they were checked in.
`only` is one function with type parameters, read at unknown types with all that
it uses at them. -/
def compare (all : List Module) (w : World) (only : Option String := none) (what : Reading := {}) (hints := useLambdaHints) : Err Unit := do
  let go := fun (v : View) (x : R Unit) => match (x.run v).run {env := w.env} with
    | .ok _ => (pure () : Err Unit)
    | .error (.wrong m) => throw s!"the translation differs from its source, or could not be compared: {m}"
    | .error (.open_ ..) => throw "a match in this type cannot be compared"
    | .error (.never _) | .error .impossible => throw "absurd cannot be used in a type"
  let w := {w with defs := running w}
  unless w.sorted do throw "types that share a family are not told apart"
  let checked := bodiesOf w
  let bodies : UK3.Names.Bodies := fun k => checked[k]?.bind (·.get)
  -- What `only` uses at the unknown types was made for it alone.
  let mine := fun (ts : List TRef) => only.all fun key => ts.any (·.anyKey (·.startsWith (key ++ ".")))
  for m in all do
    let base : View := {w, all, mods := visible all m, bodies}
    for item in m.items do
      let key := m.name ++ "." ++ item.name
      match item with
      | .use .. => pure ()
      | .data d =>
        if d.ctors.isNone || what.of.any (!·.contains m.name) then continue
        if what.whole && only.isNone && d.tparams.isEmpty && !w.insts.any (·.ref.key == key) then fail d.pos s!"{d.name} was not translated"
        for i in w.insts do
          if i.ref.key == key && mine i.ref.args then
            go {base with tps := d.tparams.zip i.ref.args, hintKey := if hints then some key else none} (data i d)
      | .fn d =>
        if what.of.any (!·.contains m.name) then continue
        -- The Spec says what a filler must be, in the names of the Spec.
        let hole := m.of.bind fun s => (all.find? (·.name == s)).bind fun s =>
          match itemOf s d.name with
          | some (.fn h) => if h.body.isNone then some (s,h) else none
          | _ => none
        let (says,view) := match hole with
          | some (s,h) => (h,{base with mods := visible all s})
          | none => (d,base)
        let mut found := (if only.isNone then !d.tparams.isEmpty else only != some key) || d.body.isNone || !what.whole
        for (k,e) in w.fns do
          let e : FnEntry := e
          let .done f := e.state | continue
          unless k == key || k.startsWith (key ++ "[") do continue
          unless f.key == k && mine (e.tps.map (·.2)) do continue
          if what.done.contains k then
            go base (discard <| recorded f d)
            found := true
            continue
          let given := (says.tparams.zip (e.tps.map (·.2)))
          let hintKey := if hints then some f.key else none
          go {view with tps := given, law := d.law, hintKey} (declaration f says d {base with tps := e.tps, law := d.law, hintKey})
          found := true
        unless found do fail d.pos s!"{d.name} was not translated"

/-- What fills the declaration `k` of a Spec, as the source says it. -/
def filled (all : List Module) (k : String) : String :=
  match k.splitOn "." with
  | [s,x] =>
    let hole := (all.find? (·.name == s)).bind (itemOf · x) |>.any fun
      | .data d => d.ctors.isNone
      | .fn d => d.body.isNone
      | _ => false
    let by_ := if hole then all.find? fun m => m.of == some s && (itemOf m x).isSome else none
    (by_.map (·.name)).getD s ++ "." ++ x
  | _ => k
partial def filledRef (all : List Module) : TRef → TRef
  | .mk k as => .mk (filled all k) (as.map (filledRef all))
  | .pair b c x y => .pair b c (filledRef all x) (filledRef all y)
  | .fn once m x y => .fn once m (filledRef all x) (filledRef all y)

/-- What linking is asked: that the declaration that the source names fills each
hole of the part. The kernel has compared only the types of these, and two
functions can have one type. That the entries of the part are the same but for
the holes is what `OneContext.linkAll` gives. -/
def joined (all : List Module) (out : World) (p : Placed) : Err Unit := do
  let w := p.part.world
  let entries := w.env.log.filterMap fun (i,_) => match i with
    | .const k _ body => some (k,body.isNone)
    | .data k _ hole .. => if hole then some (k,true) else none
  unless entries.length == p.fills.length do throw "linking lost a declaration"
  for i in w.insts do
    if i.opaque_ then continue
    -- A type that refers to what fills a hole can be another family here, with
    -- other numbers. The part that made that one is compared with it.
    let ref := filledRef all i.ref
    unless out.insts.any fun j => j.ref == ref && j.info == i.info && (j.ctors == i.ctors || p.names.fams.get? i.family != some j.family) do
      throw s!"linking changed {i.ref.show true}"
  for ((k,hole),fill) in entries.zip p.fills do
    let wrong := fun (_ : Unit) => (throw s!"linking put something else in the place of {k}" : Err Unit)
    if !hole then
      -- Another part may have the same declaration.
      let same := match out.env.kernel.bodies.get? k,(w.env.kernel.bodies.get? k).map p.names.map.act with
        | some s,some t => s == t || out.env.kernel.view.act s == out.env.kernel.view.act t
        | _,_ => false
      unless fill.isNone && p.names.name k == k && same do wrong ()
    else if let some i := w.insts.find? (·.family == k) then
      let some j := out.insts.find? (·.ref == filledRef all i.ref) | wrong ()
      unless fill == some k && p.names.fams.get? k == some j.family && out.env.kernel.bodies.get? k == some (← j.whole out) do wrong ()
    else
      let some (e : FnEntry) := w.fns.lookup k | wrong ()
      let some to := fill | wrong ()
      let some (g : FnEntry) := out.fns.lookup to | wrong ()
      let .done f := g.state | wrong ()
      let base := filled all ((k.splitOn "[").head!)
      unless f.key == to && p.names.consts.get? k == some to && (to == base || to.startsWith (base ++ "[")) &&
        g.tps.map (·.2) == e.tps.map (filledRef all ·.2) do wrong ()

/-- Everything that was checked, read again. A function is read where it was
made: in the part of its module, whose holes are unknown there, so what fills
them does not matter. What no part made for itself was made while a hole was
filled, and is read in the linked world, with the types. -/
def everything (all : List Module) (b : Built) (joins := true) (hints := useLambdaHints) : Err Unit := do
  let among := fun (all ms : List Module) => let names := ms.map (·.name); all.filter fun m => names.contains m.name
  -- One program is read, in every part: what the linked world wrote out.
  let full ← b.world.written all
  let mut done := {}
  for p in b.parts do
    let mods := among full p.part.modules
    let mine := (mods.filter fun m => p.part.spec.isNone || m.of == p.part.spec).map (·.name)
    compare mods p.part.world none {whole := false, of := some mine} hints
    if joins then joined full b.world p
    for (k,(e : FnEntry)) in p.part.world.fns do
      unless (e.state matches .done _) && p.names.name k == k do continue
      unless b.world.fns.any (·.1 == k) do throw s!"linking lost {k}"
      if mine.any fun m => k.startsWith (m ++ ".") then done := done.insert k
  compare full b.world none {done} hints
  for (ms,key,w) in b.trials do compare (← w.written (among all ms)) w (some key) {} hints

end Surface.Reread
