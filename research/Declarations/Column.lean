import research.UK3.SigMap

/-! An experiment: one dependent column of declarations. The kernel of UK2 is
copied with three changes. A family may mention older constants, a constant may
claim that its values can be copied, and a view decides which bodies conversion
may use. Nothing in the production kernel imports this file. -/
namespace Decl
open UK2 (Expr E lift subst mapVars apps exposePair step compute limit checkingExhausted)
open YutaUsage (Mode Calls D Fits)
def lin := Mode.pass .linear

-- Types are scoped over the preceding bindings. A telescope is supplied
-- oldest first; the local context stores its reverse.
structure Binder where
  mode : Mode
  ty : Expr
  deriving BEq, Repr

abbrev Ctx := List Binder
abbrev Uses := Nat → D
structure Info where
  ty : Expr
  use : Uses := fun _ => 0

def Binder.index (a : Expr) : Binder := ⟨.index,a⟩
def Binder.scale (b : Binder) (u : D) := b.mode.weight * u
def Binder.close (b : Binder) (active : Bool) (u : D) : E Unit := do
  if active then unless Fits b.mode u do throw "binder usage"

-- Family identifiers refer only to earlier declarations. A direct recursive
-- position has its own syntax, with no arbitrary self occurrence in a type.
inductive Field where
  | stored (binding : Binder)
  | child (mode : Mode) (indices : List Expr)
  deriving BEq
structure Row where
  fields : List Field
  result : List Expr := []
  deriving BEq
structure Family where
  indices : List Expr
  rows : List Row
  deriving BEq

/-- `mode = .index` is a declaration that only types and proofs may use. Its
body is checked where nothing is consumed, like an argument in that position. -/
structure Entry where
  name : String
  binding : Binder
  body : Option Expr := none
  /-- For a type former: its values may be copied. -/
  share : Bool := false
/-- `defs` has the bodies that this view may see, unfolded. -/
structure Env where
  families : List (String × Bool × Family) := []
  globals : List Entry := []
  data : List String := []
  defs : List (String × Expr) := []

def Env.act (d : Env) (t : Expr) : Expr :=
  UK3.SigMap.act ⟨id,fun k => (d.defs.lookup k).getD (.global k)⟩ t
/-- Conversion with the visible definitions. -/
def Env.red (d : Env) (t : Expr) : E Expr := UK2.compute (d.act t)
-- Only previously checked transparent data may participate. An erased
-- field still holds a logical resource; an index grants no permission.
def claimed (data : List String) : Expr → Bool
  | .global id => data.contains id
  | .app f _ => claimed data f
  | _ => false

def shareShape (data : List String) : Expr → Bool
  | .univ _ | .pi .many .. => true
  | .fam id _ | .global id => data.contains id
  | .app f _ => claimed data f
  | .sigma b c a e =>
    (b == .index || shareShape data a) && (c == .index || shareShape data e)
  | _ => false

def Binder.validate (b : Binder) (d : Env) : E Unit := do
  if b.mode == .pass .reuse || b.mode == .pass .ghostReuse then
    unless shareShape d.data (← d.red b.ty) do throw "sharing requires evidence"

def same (d : Env) (a b : Expr) : E Unit := do
  unless (← d.red a) == (← d.red b) do throw s!"type mismatch: {repr a} vs {repr b}"

-- Application, pair introduction and constructor introduction all use this
-- rule. Even an index with zero resource cost must pass the type check.
def checkArgsFrom (d : Env) (check : Bool → Expr → E Info) (active : Bool) :
    List Expr → List Binder → List Expr → E Uses
  | _,[],[] => return fun _ => 0
  | seen,b::bs,x::xs => do
    let p ← check (active && b.mode.consumes) x
    same d p.ty (subst seen b.ty)
    let rest ← checkArgsFrom d check active (x::seen) bs xs
    return fun i => b.scale (p.use i) + rest i
  | _,_,_ => throw "arity"

def checkArgs (d : Env) (check : Bool → Expr → E Info) (active : Bool) :=
  checkArgsFrom d check active []

-- A kept field is passed once with its contract. Descent replaces that
-- permission with an index and a result under the original contract.
def Binder.descend (b : Binder) (ih : Expr) : Ctx :=
  [⟨b.mode,ih⟩,.index b.ty]


def descentCost (modes : List Mode) (channel : Fin 2) :=
  (modes.map fun m => YutaUsage.rank (m.weight.get channel)).sum

def family (d : Env) (i : String) : E Family := do
  let some (_,f) := d.families.lookup i | throw s!"unknown family {i}"
  return f

def Field.binding (id : String) : Field → Binder
  | .stored b => b
  | .child mode xs => ⟨mode,.fam id xs⟩

def sortLevel (d : Env) (a : Expr) : E Nat := do
  let .univ l ← d.red a | throw "expected universe"
  return l

/-- The universe that a motive of this type lands in. -/
def motiveLevel : Expr → Nat
  | .pi _ _ _ e => motiveLevel e
  | .univ l => l
  | _ => 0

def motiveTy (id : String) (f : Family) (l : Nat := 0) : Expr :=
  let xs := (List.range f.indices.length).reverse.map Expr.var
  f.indices.foldr (Expr.pi .many .index)
    (.pi .many .index (.fam id xs) (.univ l))

-- The checker and Rows adapter use the same scoped expansion.
structure Branch where
  ctx : Ctx := []
  originals : List Expr := []
  slots : List Expr := []
  recursive : List Mode := []

def Branch.push (s : Branch) (added : Ctx) (recModes : List Mode) : Branch :=
  let shift := lift added.length
  {ctx := added ++ s.ctx
   originals := .var (added.length-1) :: s.originals.map shift
   slots := s.slots.map shift ++ [.var 0]
   recursive := recModes ++ s.recursive}

def Branch.arg (s : Branch) (b : Binder) : Binder :=
  {b with ty := subst s.originals b.ty}

def Branch.ih (s : Branch) (m : Expr) (ix : List Expr) :=
  apps (lift (s.ctx.length+1) m)
    (ix.map (fun x => lift 1 (subst s.originals x)) ++ [.var 0])

def grow (id : String) (m : Expr) : Branch → List Field → List Bool → E Branch
  | s,[],[] => .ok s
  | s,f::fs,false::rs => grow id m (s.push [s.arg (f.binding id)] []) fs rs
  | s,.child b ix::fs,true::rs =>
    let x := s.arg ⟨b,.fam id ix⟩
    grow id m (s.push (x.descend (s.ih m ix)) [b]) fs rs
  | _,.stored _::_,true::_ => throw "recursion on stored field"
  | _,_,_ => throw "route length"

def buildScope (id : String) (row : Row) (bits : List Bool) (m : Expr) : E Branch :=
  grow id m {} row.fields bits

-- The layout is newest first. A recursive field adds its IH at slot zero.
def layout : List Bool → Nat × List Expr
  | [] => (0,[])
  | r::rs =>
    let (n,vs) := layout rs
    let w := if r then 2 else 1
    (w+n,.var (w-1)::vs.map (lift w))

def branchScope (id : String) (row : Row) (bits : List Bool) (m : Expr) : E Branch := do
  let s ← buildScope id row bits m
  let (width,vars) := layout bits.reverse
  if bits.length == row.fields.length && s.ctx.length == width &&
      s.originals == vars then return s
  throw "branch layout"

def Branch.abstractBody (scope : Branch) (body : Expr) : Expr :=
  scope.ctx.foldl (fun t b => Expr.lam .once b.mode b.ty t) body

def Branch.goal (scope : Branch) (id : String) (j : Nat) (row : Row) (m : Expr) : Expr :=
  apps (lift scope.ctx.length m)
    (row.result.map (subst scope.originals) ++ [.intro id j scope.originals.reverse])

def Branch.expected (scope : Branch) (id : String) (j : Nat) (row : Row) (m : Expr) : Expr :=
  scope.ctx.foldl (fun t b => .pi .once b.mode b.ty t) (scope.goal id j row m)

def methodTy (id : String) (j : Nat) (row : Row) (bits : List Bool) (m : Expr) : E Expr := do
  return (← branchScope id row bits m).expected id j row m

-- With linear external capture the branch demand plus the weighted cost of
-- descents must be exactly one on every branch. All-zero is also safe.
def cost (plans : List (List Mode × Info)) (i : Nat) (c : Fin 2) : YutaUsage.Q :=
  if plans.all (fun (_,p) => (p.use i).get c == 0) then 0
  else if plans.all (fun (bs,p) => YutaUsage.rank ((p.use i).get c) + descentCost bs c == 1)
    then 1 else .many

def charge (plans : List (List Mode × Info)) (i : Nat) : D :=
  let l := cost plans i 0
  let r := cost plans i 1
  if h : YutaUsage.rank r ≤ YutaUsage.rank l then YutaUsage.pair l r h
  else (Mode.pass .reuse).weight

def infer (d : Env) : Nat → Bool → Ctx → Expr → E Info
  | 0,_,_,_ => throw checkingExhausted
  | n+1,active,g,t => do
    let go := infer d n
    let check := go active g
    let args := checkArgs d (fun live => go live g) active
    let indices := fun types xs => checkArgs d (fun live => go live g) false
      (List.map Binder.index types) xs
    let sortOf := fun ctx a => do sortLevel d (← go false ctx a).ty
    match t with
    | .var i =>
      let some binding := g[i]? | throw "unbound index"
      return ⟨lift (i+1) binding.ty, fun j => if active && i == j then 1 else 0⟩
    | .global id =>
      let some (entry,i) := d.globals.zipIdx.find? (fun (e,_) => e.name == id)
        | throw "unknown global"
      -- Global slots follow the locals, so ordinary binder discharge
      -- shifts their demands just as it shifts an outer local.
      return ⟨entry.binding.ty,fun j => if active && j == g.length+i then 1 else 0⟩
    | .univ l => return {ty := .univ (l+1)}
    | .pi _ b a e | .sigma b _ a e =>
      let l ← sortOf g a
      (Binder.mk b a).validate d
      let r ← sortOf (⟨b,a⟩::g) e
      if let .sigma _ c .. := t then (Binder.mk c e).validate d
      return {ty := .univ (max l r)}
    | .lam k b a e =>
      discard <| sortOf g a
      (Binder.mk b a).validate d
      let p ← go active (⟨b,a⟩::g) e
      (Binder.mk b a).close active (p.use 0)
      if active && k == .many then
        for (binding,i) in (g ++ d.globals.map Entry.binding).zipIdx do
          unless binding.mode.weight.get 0 == .many || (p.use (i+1)).get 0 == 0 do throw "capture"
      return ⟨.pi k b a p.ty,fun i => p.use (i+1)⟩
    | .app f x =>
      let p ← check f
      let .pi _ b a e ← d.red p.ty | throw "expected pi"
      let uses ← args [⟨b,a⟩] [x]
      return ⟨subst [x] e, fun i => p.use i + uses i⟩
    | .pack s x y =>
      discard <| sortOf g s
      let .sigma b c a e ← d.red s | throw "expected sigma"
      return ⟨s,← args [⟨b,a⟩,⟨c,e⟩] [x,y]⟩
    | .split x m e =>
      let p ← check x
      let .sigma b c a u ← d.red p.ty | throw "expected pair"
      discard <| sortOf (.index p.ty::g) m
      let q ← go active (⟨c,u⟩::⟨b,a⟩::g) e
      same d q.ty (exposePair p.ty m)
      (Binder.mk b a).close active (q.use 1)
      (Binder.mk c u).close active (q.use 0)
      return ⟨subst [x] m,fun i => p.use i + q.use (i+2)⟩
    | .fam id xs =>
      let f ← family d id
      discard <| indices f.indices xs
      return {ty := .univ 0}
    | .intro id j xs =>
      let f ← family d id
      let some row := f.rows[j]? | throw "invalid constructor"
      let u ← args (row.fields.map (Field.binding id)) xs
      return ⟨.fam id (row.result.map (subst xs.reverse)),u⟩
    | .elim id routes m bs x =>
      let f ← family d id
      unless routes.length == f.rows.length && bs.length == f.rows.length do throw "coverage"
      let land ← d.red (← go false g m).ty
      same d land (motiveTy id f (motiveLevel land))
      let p ← check x
      let .fam k ix ← d.red p.ty | throw "expected family"
      unless k == id do throw "wrong subject"
      let plans ← ((f.rows.zipIdx).zip (routes.zip bs)).mapM fun ((row,j),(bits,b)) => do
        let scope ← branchScope id row bits m
        let want := scope.expected id j row m
        let q ← check b
        same d q.ty want
        return (scope.recursive,q)
      return ⟨apps m (ix ++ [x]),fun i => p.use i + charge plans i⟩

-- Fix a declaration under the projection onto its own telescope.
def restrictVars (n d i : Nat) : Expr :=
  if i < n then .var (i+d) else .univ 0

def rowClosed (row : Row) := row.result.all fun t =>
  mapVars (restrictVars row.fields.length) 0 t == t

def registerFamily (d : Env) (id : String) (f : Family) (transparent : Bool) : E Env := do
  unless f.rows.all rowClosed do throw "unbound index in result"
  if (d.families.lookup id).isSome then throw "duplicate family"
  let mut ctx : Ctx := []
  for a in f.indices do
    same d (← infer d limit false ctx a).ty (.univ 0)
    ctx := .index a::ctx
  for row in f.rows do
    let mut g : Ctx := []
    for a in row.fields do
      let b := a.binding id
      match a with
      | .stored _ => same d (← infer d limit false g b.ty).ty (.univ 0)
      | .child _ ix => discard <| checkArgs d (fun live => infer d limit live g) false (f.indices.map Binder.index) ix
      -- A recursive hypothesis for sharing is valid only at direct
      -- child positions. Stored fields still see just the older registry.
      let registry := match a with
        | .child .. => if transparent then id::d.data else d.data
        | .stored .. => d.data
      b.validate {d with data := registry}
      g := b::g
    discard <| checkArgs d (fun live => infer d limit live g) false
      (f.indices.map Binder.index) row.result
  return {d with families := (id,false,f)::d.families}

def declare (d : Env) (id : String) (f : Family) : E Env :=
  registerFamily d id f false


def storedSafe (d : Env) : List Field → E Unit
  | [] => .ok ()
  | .child .. :: fs => storedSafe d fs
  | .stored b :: fs => do
    if b.mode != .index then
      unless shareShape d.data (← d.red b.ty) do throw "opaque resource in data"
    storedSafe d fs

/-- Which condition an experiment leaves out. -/
inductive Mutation where
  | none | noClaim | liveLaw | noStored | emptyType | noOrder
  deriving BEq, Repr

inductive Declaration where
  | data (key : String) (share : Bool) (f : Family)
  | const (e : Entry)

def Env.has (d : Env) (k : String) : Bool :=
  d.globals.any (·.name == k) || (d.families.lookup k).isSome

/-- A type former `Δ → Type` whose every instance can be copied. -/
def former (d : Env) : Expr → E Bool
  | .univ 0 => return true
  | .pi _ _ _ t => former d t
  | _ => return false
def allShare (d : Env) : Nat → Expr → E Bool
  | n+1,.pi _ _ _ t => allShare d n t
  | 0,t => return shareShape d.data t
  | n+1,.lam _ _ _ t => allShare d n t
  | _+1,t => return claimed d.data t
def arity : Expr → Nat
  | .pi _ _ _ t => arity t + 1
  | _ => 0

/-- Add one declaration. `visible` says whether later declarations in this view
may compute with the body. -/
def Env.add (d : Env) (x : Declaration) (visible : Bool) (mu : Mutation := .none) : E Env := do
  match x with
  | .data key share f =>
    if d.has key then throw "duplicate name"
    let next ← registerFamily d key f share
    if share then
      unless mu == .noStored do storedSafe d (f.rows.flatMap Row.fields)
      return {next with families := (key,true,f)::d.families, data := key::d.data}
    return next
  | .const e =>
    if d.has e.name then throw "duplicate name"
    discard <| sortLevel d (← infer d limit false [] e.binding.ty).ty
    e.binding.validate d
    let ty ← d.red e.binding.ty
    if e.share then
      unless ← former d ty do throw "only a type can be shared"
    let mut defs := d.defs
    if let some t := e.body then
      let live := e.binding.mode.consumes
      let p ← infer d limit live [] t
      same d p.ty e.binding.ty
      for (dep,i) in d.globals.zipIdx do
        let u := p.use i
        if u.get 0 != 0 && !(mu == .liveLaw) then
          unless dep.binding.mode.weight.get 0 == .many do throw "global capture"
          dep.binding.close true u
      if e.share && mu != .noClaim then
        unless ← allShare d (arity ty) (← d.red t) do throw "the type holds a resource"
      if visible then defs := (e.name,d.act t)::defs
    return {d with globals := e::d.globals, defs, data := if e.share then e.name::d.data else d.data}

end Decl
