import Std.Data.HashMap
import Surface.Link
import research.UK3.Similar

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

inductive Stop where
  | wrong (msg : String)
  | open_ (value type : Expr)
  /-- What is known in this case is contradictory. -/
  | never

structure View where
  w : World
  all : List Module
  mods : List String
  tps : List (String × TRef) := []
  vars : List (String × Expr × Expr) := []
  law : Bool := false
  /-- What each function name stands for, with its place among the globals. -/
  bodies : UK3.Names.Bodies := fun _ => none

/-- A `fn(...)` that is compared where the kernel term has a function. -/
structure Waiting where
  name : String
  view : View
  pos : Pos
  params : List Param
  body : Syn
  type : Expr

/-- One way through the matches: what the opened values turned out to be.
Reading again after a value was opened makes the same constants under the same
names, so `parts`, which name its fields, are counted apart. -/
structure Case where
  env : UK2.Env
  next : Nat := 0
  parts : Nat := 0
  facts : List (Expr × Expr) := []
  waiting : List Waiting := []

abbrev R := ReaderT View (StateT Case (Except Stop))

private def wrong (p : Pos) (m : String) : R α := throw (.wrong s!"{p.show}: {m}")
private def ofE (x : E α) : R α := match x with
  | .ok a => return a
  | .error m => throw (.wrong m)

/-- Moving a value along an equation does not change it: a proof without
unknowns always computes to `refl`. So a move along a proof that is still
unknown is dropped. The index of `refl` stays unknown; where a result really
depends on it, the comparison fails. -/
private partial def unmoved (t : Expr) : Expr :=
  match t with
  | .pi k b a t => .pi k b (unmoved a) (unmoved t)
  | .lam k b a t => .lam k b (unmoved a) (unmoved t)
  | .sigma b c a t => .sigma b c (unmoved a) (unmoved t)
  | .app f x => .app (unmoved f) (unmoved x)
  | .pack a x y => .pack (unmoved a) (unmoved x) (unmoved y)
  | .split x m b => .split (unmoved x) (unmoved m) (unmoved b)
  | .fam k xs => .fam k (xs.map unmoved)
  | .intro k j xs => .intro k j (xs.map unmoved)
  | .elim k r m bs x =>
    match isEq k,r,bs with
    | true,[fields],[b] => apps (unmoved b) (fields.map fun _ => .global "$same")
    | _,_,_ => .elim k r (unmoved m) (bs.map unmoved) (unmoved x)
  | t => t

private def settle (t : Expr) : R Expr := do
  let facts := (← get).facts
  let mut t ← ofE (compute (unmoved (← ofE (compute (expand (← read).w.defs t)))))
  for _ in List.range 64 do
    let next ← ofE (compute (facts.foldl (fun t (x,y) => replace x y 0 t) t))
    if next == t then return t
    t := next
  throw (.wrong "the equations of a case do not settle")

private def known (x : String) (a : Expr) : R Expr := do
  modify fun s => {s with env := {s.env with globals := ⟨x,⟨reuse,a⟩,.external⟩ :: s.env.globals}}
  return .global x

private def fresh (a : Expr) : R Expr := do
  let n := (← get).next
  modify fun s => {s with next := n+1}
  known s!"${n}" a

/-- A field of a value that was opened. -/
private def part (a : Expr) : R Expr := do
  let n := (← get).parts
  modify fun s => {s with parts := n+1}
  known s!"$part{n}" a

private def waits (t : Expr) : R Bool :=
  return anyGlobal ((← get).waiting.map (·.name)).contains t

/-- Ask for the cases of `v`. The constant of a `fn(...)` that waits is made anew
when the case is read again, where its number may go to another function, so
nothing can be known about a value with one. -/
private def openUp (v a : Expr) : R α := do
  if (← waits v) || (← waits a) then throw (.wrong "a match on a value that depends on a match inside fn(...) cannot be compared; give this function a name")
  throw (.open_ v a)

/-- `t` under one new binder that stands for the constant `c`. -/
private def bindIn (c t : Expr) : R Expr := do
  if ← waits t then throw (.wrong "a match inside fn(...) cannot be compared in a type; give this function a name")
  return replace (lift 1 c) (.var 0) 0 (lift 1 t)

/-! Types -/

private def fillerOf (v : View) (m : String) (has : Module → Bool) : Option Module :=
  v.all.find? fun n => n.of == some m && v.w.fillers.contains (m,n.name) && has n

private def itemOf (m : Module) (x : String) : Option Item := m.items.find? fun i => !(i matches .use ..) && i.name == x

/-- The declaration that a type name means here, and the key it has after the
holes are filled. -/
private def typeNamed (x : String) : R (Option (DataDecl × String)) := do
  let v ← read
  for m in v.mods do
    let some mod := v.all.find? (·.name == m) | continue
    if let some (.data d) := itemOf mod x then
      let by_ := if d.ctors.isSome then none else fillerOf v m fun n => itemOf n x matches some (.data _)
      return some (d,(by_.map (·.name)).getD m ++ "." ++ x)
  return none

private def instNamed (p : Pos) (t : TRef) : R Inst := do
  let some i := (← read).w.insts.find? (·.ref == t) | wrong p s!"{t.show false} was not translated"
  return i

/-- Whether a type, as written here, is information. -/
private partial def refIsInfo (p : Pos) : TRef → R Bool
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

private partial def isInfo (e : Syn) : R Bool := do
  match e with
  | .same .. => return true
  | .tuple _ a t => return (← (a.ty.map isInfo).getD (return true)) && (← isInfo t)
  | .arrow _ once .. => return !once
  | .call _ f _ => isInfo f
  | .name _ x _ =>
    if let some t := (← read).tps.lookup x then return ← refIsInfo e.pos t
    return ((← typeNamed x).map (·.1.info)).getD false
  | _ => return false

private def modeOf (u : Option Mode) (e : Syn) (law : Bool) : R Mode := do
  if let some m := u then return m
  if ← isInfo e then return reuse
  return if law then .index else lin

/-- The closed type that an argument in brackets names. -/
private partial def refOf (e : Syn) : R (Option TRef) := do
  let given := fun (t : Syn) => do
    let some r ← refOf t | wrong t.pos "expected a type"
    return r
  let one := fun (a : Param) (rest : Syn) => do
    let some t := a.ty | wrong a.pos "missing type"
    if a.name != "" && (rest.refs []).contains a.name then wrong a.pos "a type argument depends on a value"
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

/-- The kernel family that means equality at a type: two sides and the single
constructor `refl`, whose sides are the same. -/
private def equalityAt (p : Pos) (a : Expr) : R (String × List Expr) := do
  let env := (← get).env
  let (ix,types) ← match a with
    | .fam k ix => if ix.any isSort then pure ([],[a]) else do
      let f ← ofE (family env k)
      pure (ix,f.indices ++ [.fam k ((List.range ix.length).reverse.map .var)])
    | _ => pure ([],[a])
  let last := types.getLast?.getD default
  let shape : Family := ⟨types ++ [lift 1 last],[⟨types.map fun t => .stored ⟨.index,t⟩,
    ((List.range ix.length).reverse.map fun i => .var (i+1)) ++ [.var 0,.var 0]⟩]⟩
  let some (k,_) := env.families.reverse.find? fun (k,_,f) => isEq k && f == shape
    | wrong p "no equality was translated at this type"
  return (k,ix)

/-! Terms -/

private def within (vars : List (String × Expr × Expr)) (x : R α) : R α :=
  withReader (fun v => {v with vars := vars ++ v.vars}) x

/-- Independent reading of abbreviated arguments, checked against the syntax rule. -/
private def nameOf : Param → String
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

mutual
private partial def type (e : Syn) : R Expr := do
  try written e catch
    | .never => wrong e.pos "absurd cannot be used in a type"
    | s => throw s

private partial def written (e : Syn) : R Expr := do
  match e with
  | .same p a b =>
    let (x,y,t) ← try
        let (x,t) ← term a none
        pure (x,← check b t,t)
      catch
        | .open_ v a => throw (.open_ v a)
        | .never => throw .never
        | .wrong _ => do
          let (y,t) ← term b none
          pure (← check a t,y,t)
    let t ← settle t
    let (k,ix) ← equalityAt p t
    return .fam k (ix ++ [x,y])
  | .arrow _ once ps t => params ps (← read).law once fun _ => type t
  | .tuple p a t =>
    let some b := a.ty | wrong p "missing type"
    let x ← type b
    let m ← modeOf a.usage b false
    let c ← fresh x
    let y ← within [(a.name,c,x)] (type t)
    return .sigma m (← within [(a.name,c,x)] (modeOf none t false)) x (← bindIn c y)
  | .call p f xs =>
    let some r ← refOf f | wrong p "expected a type"
    family_ p r xs
  | .name p .. =>
    let some r ← refOf e | wrong p "expected a type"
    family_ p r []
  | _ => wrong e.pos "expected a type"

private partial def family_ (p : Pos) (r : TRef) (xs : List Syn) : R Expr := do
  if !r.named && !xs.isEmpty then wrong p "too many indices"
  match r with
  | .pair b c x y => return .sigma b c (← family_ p x []) (lift 1 (← family_ p y []))
  | .fn once m x y => return .pi (if once then .once else .many) m (← family_ p x []) (lift 1 (← family_ p y []))
  | .mk .. =>
  let i ← instNamed p r
  let f ← ofE (family (← get).env i.family)
  let mut done := i.sort
  for x in xs do
    let some a := f.indices[done.length]? | wrong p "too many indices"
    done := done ++ [← check x (subst done.reverse a)]
  unless done.length == f.indices.length do wrong p "missing index"
  return .fam i.family done

/-- The value of a source term that must have the type `a`. -/
private partial def check (e : Syn) (a : Expr) : R Expr := do
  let (t,b) ← term e (some a)
  unless b == a do
    unless (← settle b) == (← settle a) do wrong e.pos "a value of another type"
  return t

/-- A function type, from its parameters as written. -/
private partial def params (ps : List Param) (law once : Bool) (out : List Expr → R Expr) (seen : List Expr := []) : R Expr := do
  match ps with
  | [] => out seen
  | a::ps =>
    let some t := a.ty | wrong a.pos "missing type"
    let x ← type t
    let m ← modeOf a.usage t law
    let c ← fresh x
    let rest ← within [(a.name,c,x)] (params ps law (once || !YutaUsage.unrestricted m) out (seen ++ [c]))
    return .pi (if once then .once else .many) m x (← bindIn c rest)

/-- The value and the type of a source term. A match that depends on an
unknown value stops here and asks for the cases of that value. -/
private partial def term (e : Syn) (want : Option Expr) : R (Expr × Expr) := do
  match e with
  | .name p x ts =>
    if ts.isEmpty then
      if let some r := (← read).vars.lookup x then return r
    if x == "refl" then
      let some g := want | wrong p "refl"
      let .fam k all ← settle g | wrong p "refl"
      let (true,y::x::_) := (isEq k,all.reverse) | wrong p "refl"
      unless x == y do wrong p "refl between different values"
      return (.intro k 0 all.dropLast,g)
    if isUpper x then return ← build p x [] want
    function p x ts [] want
  | .call p (.name q x ts) xs =>
    if let some (f,a) := (← read).vars.lookup x then return ← apply p f a xs
    if let ("absurd",[x]) := (x,xs) then
      let .fam k all ← settle (← term x none).2 | wrong p "absurd needs an equation"
      let (true,.intro _ i _::.intro _ j _::_) := (isEq k,all.drop (all.length-2)) | wrong p "absurd needs two constructors"
      if i == j then wrong p "absurd needs two different constructors"
      throw .never
    if isUpper x then return ← build q x xs want
    function q x ts xs want
  | .call p f xs =>
    let (f,a) ← term f none
    apply p f a xs
  | .bind _ _ q t x b =>
    let (v,a) ← match t with
      | some t => do
        let a ← type t
        pure (← check x a,a)
      | none => term x none
    let some vars ← bindPat q v a | wrong q.pos "the pattern does not fit"
    within vars (term b want)
  | .cases p x eq arms =>
    let (v,a) ← term x none
    let same ← if eq == "" then pure [] else do
      let v ← settle v
      let (k,ix) ← equalityAt p (← settle a)
      pure [(eq,Expr.intro k 0 (ix ++ [v]),Expr.fam k (ix ++ [v,v]))]
    for (q,b) in arms do
      if let some vars ← bindPat q v a then
        -- A recursion goes by cases even where its first arm takes everything.
        if q matches .var .. | .wild _ then
          if let .fam k ix ← settle a then
            if !((← settle v) matches .intro ..) && arms.any (·.1 matches .ctor ..) then openUp (← settle v) (.fam k ix)
        return ← within (same ++ vars) (term b want)
    if arms.isEmpty then
      if let .fam k ix ← settle a then
        if let some i := (← read).w.instOf k ix then
          if !i.opaque_ && (← ofE (family (← get).env k)).rows.isEmpty then throw .never
    wrong p "no case fits this value"
  | .lam p ps body =>
    let some g := want | wrong p "a function needs a type here"
    lambda p ps body g
  | .tuple p a b =>
    let some x := a.ty | wrong p "pair"
    match want with
    | some g =>
      let .sigma c d s t ← settle g | wrong p "a pair of another type"
      let u ← check x s
      let v ← check b (subst [u] t)
      return (.pack (.sigma c d s t) u v,g)
    | none =>
      let (u,s) ← term x none
      let (v,t) ← term b none
      let known := (← read).w.env.data
      let mode := fun a => do return if shareShape known (← settle a) then reuse else lin
      let g := Expr.sigma (← mode s) (← mode t) s (lift 1 t)
      return (.pack g u v,g)
  | .rewrite p back e b => do
    let some g := want | wrong p "a rewrite needs a type here"
    let .fam k all ← settle (← term e none).2 | wrong p "rewrite needs an equation"
    let (true,y::x::_) := (isEq k,all.reverse) | wrong p "rewrite needs an equation"
    let (x,y) := if back then (y,x) else (x,y)
    return (← check b (replace x y 0 (← settle g)),g)
  | _ => wrong e.pos "expected a value"

private partial def lambda (p : Pos) (ps : List Param) (body : Syn) (g : Expr) : R (Expr × Expr) := do
  match ps with
  | [] => return (← check body g,g)
  | a::rest =>
    let .pi k m x t ← settle g | wrong p "a function of another type"
    let c ← fresh x
    let later : R (Expr × Expr) := do
      let f ← fresh g
      let .global name := f | wrong p "fn"
      let w : Waiting := ⟨name,← read,p,ps,body,g⟩
      modify fun s => {s with waiting := w::s.waiting}
      return (f,g)
    try
      let (b,_) ← within [(nameOf a,c,x)] (lambda p rest body (subst [c] t))
      if ← waits b then later else return (.lam k m x (← bindIn c b),g)
    catch
      | .open_ v a => do
        -- Only a value that was there before this function can be opened outside it.
        let env := (← get).env
        if c == v || anyGlobal (fun x => .global x == c || !env.globals.any (·.name == x)) v then later
        else throw (.open_ v a)
      | .never => later
      | s => throw s

private partial def apply (p : Pos) (f a : Expr) (xs : List Syn) : R (Expr × Expr) := do
  match xs with
  | [] => return (f,a)
  | x::xs =>
    let .pi _ _ d t ← settle a | wrong p "too many arguments"
    let (v,b) ← term x (some d)
    unless (← settle b) == (← settle d) do wrong x.pos "an argument of another type"
    apply p (.app f v) (subst [v] t) xs

/-- A constructor, by the type it is expected to build. -/
private partial def build (p : Pos) (c : String) (xs : List Syn) (want : Option Expr) : R (Expr × Expr) := do
  let v ← read
  match want with
    | some g => do
      let .fam k ix ← settle g | wrong p s!"{c} builds another type"
      let some i := v.w.instOf k ix | wrong p s!"{c} builds another type"
      buildIn p c xs i
    | none => do
      let owner := v.mods.findSome? fun m => (v.all.find? (·.name == m)).bind fun mod =>
        mod.items.findSome? fun
          | .data d => if (d.ctors.getD []).any (·.name == c) then some (m ++ "." ++ d.name) else none
          | _ => none
      let some key := owner | wrong p s!"unknown constructor {c}"
      -- Type parameters are the ones that fit the fields.
      let mut fits : List (Expr × Expr) := []
      for i in v.w.insts do
        if i.ref.key == key then
          let r ← try some <$> buildIn p c xs i catch
            | .wrong _ => pure none
            | s => throw s
          fits := fits ++ r.toList
      match fits with
      | [r] => return r
      | [] => wrong p s!"{c} was not translated for these fields"
      | _ => wrong p s!"the type of {c} is not clear here"

private partial def buildIn (p : Pos) (c : String) (xs : List Syn) (inst : Inst) : R (Expr × Expr) := do
  let some (_,j) := inst.ctors.find? (·.1 == c) | wrong p s!"{c} builds another type"
  let some row := (← ofE (family (← get).env inst.family)).rows[j]? | wrong p "missing constructor"
  unless row.fields.length == xs.length do wrong p "field count"
  let mut seen : List Expr := []
  for (x,f) in xs.zip row.fields do
    seen := (← check x (subst seen (f.binding inst.family).ty)) :: seen
  return (.intro inst.family j seen.reverse,.fam inst.family (row.result.map (subst seen)))

/-- A declared function, after the holes are filled. Type parameters that
were left out are the ones that fit. -/
private partial def function (p : Pos) (x : String) (ts : List Syn) (xs : List Syn) (want : Option Expr) :
    R (Expr × Expr) := do
  let v ← read
  let found := v.mods.findSome? fun m => (v.all.find? (·.name == m)).bind fun mod =>
    match itemOf mod x with
    | some (.fn d) => some (m,d)
    | _ => none
  let some (m,d) := found | wrong p s!"unknown name {x}"
  let by_ := if d.body.isSome then none else fillerOf v m fun n => itemOf n x matches some (.fn _)
  let base := (by_.map (·.name)).getD m ++ "." ++ x
  let known := fun key => match v.w.fns.lookup key with
    | some {state := .done f, ..} => some f
    | _ => none
  let call := fun (f : FnInfo) => do
    let head := Expr.global f.key
    apply p head f.ty xs
  if d.tparams.isEmpty then
    let some f := known base | wrong p s!"{x} was not translated"
    return ← call f
  let given ← ts.mapM fun t => do
    let some r ← refOf t | wrong t.pos "expected a type"
    return r
  let keys := v.w.fns.filterMap fun (k,(e : FnEntry)) =>
    if k.startsWith (base ++ "[") && (ts.isEmpty || e.tps.map (·.2) == given) then some k else none
  let mut fits : List (Expr × Expr) := []
  for key in keys do
    let some f := known key | continue
    let r ← try some <$> call f catch
      | .wrong _ => pure none
      | s => throw s
    let some (t,a) := r | continue
    let ok ← match want with
      | some g => do pure ((← settle a) == (← settle g))
      | none => pure true
    -- Two parts of a program may each have made the function at one type.
    if ok then
      let known ← fits.anyM fun (u,_) => do return (← settle u) == (← settle t)
      unless known do fits := fits ++ [(t,a)]
  match fits with
  | [r] => return r
  | [] => wrong p s!"{x} was not translated for these arguments"
  | _ => wrong p s!"the type parameters of {x} are not clear here"

/-- The names a pattern gives to the parts of a value, or `none` when the
value has another shape. An unknown value is opened first. -/
private partial def bindPat (q : Pat) (v a : Expr) : R (Option (List (String × Expr × Expr))) := do
  match q with
  | .wild _ => return some []
  | .var _ x => return some [(x,v,a)]
  | .tuple p l r =>
    let .sigma _ _ s t ← settle a | wrong p "a pair pattern for another type"
    let .pack _ x y ← settle v | openUp (← settle v) (← settle a)
    let some xs ← bindPat l x s | return none
    let some ys ← bindPat r y (subst [x] t) | return none
    return some (ys ++ xs)
  | .ctor p c args =>
    let .fam k ix ← settle a | wrong p "a constructor pattern for another type"
    let some inst := (← read).w.instOf k ix | wrong p "a constructor pattern for another type"
    let some (_,j) := inst.ctors.find? (·.1 == c) | wrong p s!"{c} builds another type"
    let .intro _ i xs ← settle v | openUp (← settle v) (.fam k ix)
    if i != j then return none
    let some row := (← ofE (family (← get).env k)).rows[j]? | wrong p "missing constructor"
    unless args.length == xs.length && row.fields.length == xs.length do wrong p "field count"
    let mut out : List (String × Expr × Expr) := []
    let mut seen : List Expr := []
    for (q,x,f) in args.zip (xs.zip row.fields) do
      let some more ← bindPat q x (subst seen (f.binding k).ty) | return none
      out := more ++ out
      seen := x::seen
    return some out
end

/-! Comparing -/

/-- Learn what two equal indices say about unknown values. `none` when they
cannot be equal. -/
private partial def agree (a b : Expr) : R Bool := do
  let a ← settle a
  let b ← settle b
  if a == b then return true
  match a,b with
  | .intro _ i xs,.intro _ j ys =>
    if i != j || xs.length != ys.length then return false
    (xs.zip ys).allM fun (x,y) => agree x y
  | .intro ..,_ => modify fun s => {s with facts := s.facts ++ [(b,a)]}; return true
  | _,_ => modify fun s => {s with facts := s.facts ++ [(a,b)]}; return true

/-- Every shape that an unknown value can have, each as its own case. -/
private def shapes (v a : Expr) : R (List (R Unit)) := do
  let learn := fun t => modify fun s => {s with facts := s.facts ++ [(v,t)]}
  match a with
  | .sigma b c s t =>
    return [do
      let x ← part s
      let y ← part (subst [x] t)
      learn (.pack (.sigma b c s t) x y)]
  | .fam k ix =>
    let f ← ofE (family (← get).env k)
    let some inst := (← read).w.instOf k ix | throw (.wrong "match on another type")
    if inst.opaque_ then throw (.wrong "match on a type without known constructors")
    return f.rows.zipIdx.filterMap fun (row,j) =>
      if !inst.ctors.any (·.2 == j) then none else some do
        let mut seen : List Expr := []
        for f in row.fields do seen := (← part (subst seen (f.binding k).ty)) :: seen
        for (r,i) in row.result.zip ix do
          unless ← agree i (subst seen r) do throw (.wrong "$impossible")
        learn (.intro k j seen.reverse)
  | _ => throw (.wrong "match on another type")

/-- Compare in every case. The state holds what is known about the case. -/
private partial def everywhere (n : Nat) (x : R Unit) : R Unit := do
  let start ← get
  let v ← read
  match (x.run v).run start with
  | .ok _ | .error .never => return
  | .error (.wrong m) => throw (.wrong m)
  | .error (.open_ t a) =>
    let m+1 := n | throw (.wrong "too many nested cases to compare")
    for shape in ← shapes t a do
      set start
      match (shape.run v).run start with
      | .error (.wrong "$impossible") => continue
      | .error s => throw s
      | .ok (_,s) => set {s with next := start.next}; everywhere m x
    set start

/-- The source of a waiting function, at the argument `x`. -/
private def called (f : Waiting) (x : Expr) : R Expr := do
  let a::ps := f.params | throw (.wrong "fn")
  let .pi _ _ d t ← settle f.type | throw (.wrong "fn")
  let (r,_) ← withReader (fun _ => f.view) (within [(nameOf a,x,d)] (lambda f.pos ps f.body (subst [x] t)))
  return r

/-- How many steps to compare by names, before both sides are unfolded. -/
private def steps : Nat := 1000

/-- The term with the values that this case has opened, not computed. -/
private def opened (t : Expr) : R Expr := do
  let facts := (← get).facts.filter (·.1 matches .global _)
  let mut t := t
  for _ in List.range 64 do
    let next := facts.foldl (fun t (x,y) => replace x y 0 t) t
    if next == t then return t
    t := next
  return t

/-- Whether the kernel term `l` computes to the source term `r`. Only `r` can
have waiting functions in it. -/
private partial def equal (l r : Expr) : R Bool := do
  -- Unfolding every name can make a term that no memory holds, so names are
  -- compared first. A yes is what full normal forms would say
  -- (`UK3.Names.similarTells`); a no says nothing.
  if (UK3.Names.similar (← read).bodies 400 (← opened l) (← opened r) steps).1 then return true
  let l ← settle l
  let r ← settle r
  if l == r then return true
  let find := fun (r : Expr) => do
    let .global k := r | return none
    return (← get).waiting.find? (·.name == k)
  if let some f ← find r then
    let .pi _ _ d _ ← settle f.type | return false
    let c ← fresh d
    return ← holds do equal (.app l c) (← called f c)
  unless ← waits r do return false
  let all := fun (xs ys : List Expr) => do
    return xs.length == ys.length && (← (xs.zip ys).allM fun (x,y) => equal x y)
  let under := fun (a x y : Expr) => do
    let c ← fresh a
    holds (equal (subst [c] x) (subst [c] y))
  match l,r with
  | .lam k b a t,.lam j c x y | .pi k b a t,.pi j c x y =>
    return k == j && b == c && a == x && (← under a t y)
  | .fam k xs,.fam j ys => return k == j && (← all xs ys)
  | .intro k i xs,.intro j n ys => return k == j && i == n && (← all xs ys)
  | .pack a x y,.pack b u v => return a == b && (← all [x,y] [u,v])
  | .elim k i m bs x,.elim j n o cs y => return k == j && i == n && (← all (m::x::bs) (o::y::cs))
  | _,.app g y =>
    if let some f ← find g then return ← equal l (← called f y)
    let .app f x := l | return false
    all [f,x] [g,y]
  | _,_ => return false
where
  /-- In every case. An impossible case of `x` ends here, not in the caller. -/
  holds (x : R Bool) : R Bool := do
    try everywhere 64 do unless ← x do throw (.wrong "")
        return true
    catch _ => return false

/-- Compare two terms of type `a`, functions at an unknown argument. -/
private partial def equalAt (a l r : Expr) : R Bool := do
  if ← equal l r then return true
  match ← settle a with
  | .pi _ _ x t =>
    let c ← fresh x
    equalAt (subst [c] t) (.app l c) (.app r c)
  | _ => return false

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
      let x ← type t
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
          | some r => type r
          | none => pure (.fam i.family i.sort)
        unless ← sameType made (.fam i.family (row.result.map (subst seen))) do
          wrong c.pos s!"{c.name} builds another type"
      | (a,g)::rest,seen => do
        let some t := a.ty | wrong a.pos "missing type"
        let x ← type t
        let b := g.binding i.family
        unless (← sameType x (subst seen b.ty)) && b.mode == (← modeOf a.usage t false) do
          wrong a.pos s!"a field of {c.name} differs from its source"
        let v ← fresh x
        within [(a.name,v,x)] (fields rest (v::seen))
    fields (c.fields.zip row.fields) []

private def alike (p : Pos) (source kernel : Expr) : R Unit := do
  let one := oneEquality (← get).env
  unless ← equal (one (← settle kernel)) (one (← settle source)) do
    wrong p s!"translated to something else:\n  source {← pretty source}\n  kernel {← pretty kernel}"

/-- Compare the type of a declaration, then the equations of its body.
`says` is the declaration that gives the types: the hole, if there is one. -/
private partial def declaration (f : FnInfo) (says d : FnDecl) (own : View) : R Unit := do
  let some out := says.out | wrong says.pos "missing type"
  let start ← get
  -- What the kernel has checked is the entry, not our own record of it.
  let some entry := start.env.globals.find? (·.name == f.key) | wrong d.pos s!"{d.name} was not checked"
  unless (← settle entry.binding.ty) == (← settle f.ty) && (d.body.isNone || entry.source matches .definition _) do
    wrong d.pos s!"{d.name} was checked at another type"
  -- Binder by binder, so that a match in a type can depend on each of them.
  let rec says_ (ps : List Param) (once : Bool) (out : Syn) (a : Expr) : R Unit := do
    match ps,out with
    | [],.arrow _ once ps out => says_ ps once out a
    | [],.tuple p b out =>
      let some t := b.ty | wrong p "missing type"
      let .sigma m n x e ← settle a | alike p (← type (.tuple p b out)) a
      says_ [] false t x
      let c ← fresh x
      within [(b.name,c,x)] do
        unless m == (← modeOf b.usage t false) && n == (← modeOf none out false) do
          wrong p s!"a pair in {d.name} is used differently"
        says_ [] false out (subst [c] e)
    | [],_ => alike out.pos (← type out) a
    | b::ps,_ =>
      let some t := b.ty | wrong b.pos "missing type"
      let m ← modeOf b.usage t says.law
      let .pi k n x e ← settle a | wrong d.pos s!"{d.name} has fewer parameters"
      says_ [] false t x
      unless k == (if once then .once else .many) && n == m do wrong b.pos s!"{b.name} is used differently"
      let c ← fresh x
      within [(b.name,c,x)] (says_ ps (once || !YutaUsage.unrestricted m) out (subst [c] e))
  everywhere 64 do
    says_ says.params false out entry.binding.ty
  if says.law then return
  let some body := d.body | return
  let some whole := (← read).w.defs.lookup f.key | wrong d.pos s!"{d.name} has no translation"
  -- What runs has every name unfolded. Where the entry says the same, its name will do.
  let whole := if (own.bodies f.key).isSome then .global f.key else whole
  let names := d.params.map nameOf
  set start
  let rec enter : List String → Expr → Expr → List (String × Expr × Expr) → R Unit
    | [],a,t,vars => everywhere 64 do
      let (r,_) ← withReader (fun _ => {own with vars}) (term body (some a))
      unless ← equalAt a t r do
        wrong d.pos s!"{d.name} was translated to something else:\n  source {← pretty r}\n  kernel {← pretty t}"
    | x::xs,a,t,vars => do
      let .pi _ _ b e ← settle a | wrong d.pos "missing parameter"
      let c ← fresh b
      enter xs (subst [c] e) (.app t c) ((x,c,b)::vars)
  enter names f.ty whole []

/-- The checked bodies of the functions, the oldest numbered lowest: only those
that are what runs once every name in them is unfolded. Laws are never unfolded. -/
private def bodiesOf (w : World) : Std.HashMap String (Thunk (Option (Nat × Expr))) :=
  let defs := Std.HashMap.ofList w.defs
  w.env.globals.reverse.zipIdx.foldl (fun m (e,i) =>
    match e.source, defs[e.name]? with
    | .definition t, some u => m.insert e.name (.mk fun _ => if expand w.defs t == u then some (i,t) else none)
    | _, _ => m) {}

/-- Read modules again and compare them with the world they were checked in.
`only` is one function with type parameters, read at unknown types with all that
it uses at them. -/
def compare (all : List Module) (w : World) (only : Option String := none) : Err Unit := do
  let go := fun (v : View) (x : R Unit) => match (x.run v).run {env := w.env} with
    | .ok _ => (pure () : Err Unit)
    | .error (.wrong m) => throw s!"the translation differs from its source, or could not be compared: {m}"
    | .error (.open_ ..) => throw "a match in this type cannot be compared"
    | .error .never => throw "absurd cannot be used in a type"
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
        if d.ctors.isNone then continue
        if only.isNone && d.tparams.isEmpty && !w.insts.any (·.ref.key == key) then fail d.pos s!"{d.name} was not translated"
        for i in w.insts do
          if i.ref.key == key && mine i.ref.args then
            go {base with tps := d.tparams.zip i.ref.args} (data i d)
      | .fn d =>
        -- The Spec says what a filler must be, in the names of the Spec.
        let hole := m.of.bind fun s => (all.find? (·.name == s)).bind fun s =>
          match itemOf s d.name with
          | some (.fn h) => if h.body.isNone then some (s,h) else none
          | _ => none
        let (says,view) := match hole with
          | some (s,h) => (h,{base with mods := visible all s})
          | none => (d,base)
        let mut found := (if only.isNone then !d.tparams.isEmpty else only != some key) || d.body.isNone
        for (k,e) in w.fns do
          let e : FnEntry := e
          let .done f := e.state | continue
          unless k == key || k.startsWith (key ++ "[") do continue
          unless f.key == k && mine (e.tps.map (·.2)) do continue
          let given := (says.tparams.zip (e.tps.map (·.2)))
          go {view with tps := given, law := d.law} (declaration f says d {base with tps := e.tps})
          found := true
        unless found do fail d.pos s!"{d.name} was not translated"

/-- Everything that was checked, read again. -/
def everything (all : List Module) (b : Built) : Err Unit := do
  compare all b.world
  for (ms,key,w) in b.trials do compare ms w (some key)

end Surface.Reread
