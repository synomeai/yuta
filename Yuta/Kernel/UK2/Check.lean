import Yuta.Kernel.UK2.Binder
namespace UK2
open YutaUsage (Mode Calls D Fits)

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
inductive Source where
  | moduleInput
  | external
  | definition (body : Expr)
  deriving BEq
structure Entry where
  name : String
  binding : Binder
  source : Source
  deriving BEq
structure Env where
  families : List (String × Bool × Family) := []
  globals : List Entry := []
  data : List String := []
  deriving BEq

def family (d : Env) (i : String) : E Family := do
  let some (_,f) := d.families.lookup i | throw s!"unknown family {i}"
  return f

def Field.binding (id : String) : Field → Binder
  | .stored b => b
  | .child mode xs => ⟨mode,.fam id xs⟩

def sortLevel (a : Expr) : E Nat := do
  let .univ l ← compute a | throw "expected universe"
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

/-- The same, asking each branch for its count once. Otherwise every level of
nested branches multiplies the work. -/
def chargeOnce (plans : List (List Mode × Info)) (i : Nat) : D :=
  let used := plans.map fun (bs,p) => (bs,p.use i)
  let cost := fun c : Fin 2 =>
    if used.all (fun (_,u) => u.get c == 0) then 0
    else if used.all (fun (bs,u) => YutaUsage.rank (u.get c) + descentCost bs c == 1) then 1 else .many
  let l := cost 0
  let r := cost 1
  if h : YutaUsage.rank r ≤ YutaUsage.rank l then YutaUsage.pair l r h
  else (Mode.pass .reuse).weight

@[csimp] theorem charge_once : @charge = @chargeOnce := by
  funext plans i
  simp only [charge,chargeOnce,cost,List.all_map]
  rfl

def infer (d : Env) : Nat → Bool → Ctx → Expr → E Info
  | 0,_,_,_ => throw checkingExhausted
  | n+1,active,g,t => do
    let go := infer d n
    let check := go active g
    let args := checkArgs (fun live => go live g) active
    let indices := fun types xs => checkArgs (fun live => go live g) false
      (List.map Binder.index types) xs
    let sortOf := fun ctx a => do sortLevel (← go false ctx a).ty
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
      (Binder.mk b a).validate d.data
      let r ← sortOf (⟨b,a⟩::g) e
      if let .sigma _ c .. := t then (Binder.mk c e).validate d.data
      return {ty := .univ (max l r)}
    | .lam k b a e =>
      discard <| sortOf g a
      (Binder.mk b a).validate d.data
      let p ← go active (⟨b,a⟩::g) e
      (Binder.mk b a).close active (p.use 0)
      if active && k == .many then
        for (binding,i) in (g ++ d.globals.map Entry.binding).zipIdx do
          unless binding.mode.weight.get 0 == .many || (p.use (i+1)).get 0 == 0 do throw "capture"
      return ⟨.pi k b a p.ty,fun i => p.use (i+1)⟩
    | .app f x =>
      let p ← check f
      let .pi _ b a e ← compute p.ty | throw "expected pi"
      let uses ← args [⟨b,a⟩] [x]
      return ⟨subst [x] e, fun i => p.use i + uses i⟩
    | .pack s x y =>
      discard <| sortOf g s
      let .sigma b c a e ← compute s | throw "expected sigma"
      return ⟨s,← args [⟨b,a⟩,⟨c,e⟩] [x,y]⟩
    | .split x m e =>
      let p ← check x
      let .sigma b c a u ← compute p.ty | throw "expected pair"
      discard <| sortOf (.index p.ty::g) m
      let q ← go active (⟨c,u⟩::⟨b,a⟩::g) e
      same q.ty (exposePair p.ty m)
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
      let land ← compute (← go false g m).ty
      same land (motiveTy id f (motiveLevel land))
      let p ← check x
      let .fam k ix ← compute p.ty | throw "expected family"
      unless k == id do throw "wrong subject"
      let plans ← ((f.rows.zipIdx).zip (routes.zip bs)).mapM fun ((row,j),(bits,b)) => do
        let scope ← branchScope id row bits m
        let want := scope.expected id j row m
        let q ← check b
        same q.ty want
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
    same (← infer d limit false ctx a).ty (.univ 0)
    ctx := .index a::ctx
  for row in f.rows do
    let mut g : Ctx := []
    for a in row.fields do
      let b := a.binding id
      match a with
      | .stored _ => same (← infer d limit false g b.ty).ty (.univ 0)
      | .child _ ix => discard <| checkArgs (fun live => infer d limit live g) false (f.indices.map Binder.index) ix
      -- A recursive hypothesis for sharing is valid only at direct
      -- child positions. Stored fields still see just the older registry.
      let registry := match a with
        | .child .. => if transparent then id::d.data else d.data
        | .stored .. => d.data
      b.validate registry
      g := b::g
    discard <| checkArgs (fun live => infer d limit live g) false
      (f.indices.map Binder.index) row.result
  return {d with families := (id,false,f)::d.families}

def declare (d : Env) (id : String) (f : Family) : E Env :=
  registerFamily d id f false

-- Check the non-recursive part of the structural sharing proof in the
-- *old* registry. Even erased evidence may carry a linear obligation.
def storedSafe (data : List String) : List Field → E Unit
  | [] => .ok ()
  | .child .. :: fs => storedSafe data fs
  | .stored b :: fs => do
    if b.mode != .index then
      unless shareShape data (← compute b.ty) do throw "opaque resource in data"
    storedSafe data fs

def declareData (d : Env) (id : String) (f : Family) : E Env := do
  let next ← registerFamily d id f true
  storedSafe d.data (f.rows.flatMap Row.fields)
  return {next with families := (id,true,f)::d.families, data := id::d.data}

theorem declaredStorage {d out : Env} {id : String} {f : Family}
    (ok : declareData d id f = .ok out) :
    storedSafe d.data (f.rows.flatMap Row.fields) = .ok () := by
  unfold declareData at ok
  cases reg : registerFamily d id f true with
  | error => rw [reg] at ok; contradiction
  | ok v =>
    cases safe : storedSafe d.data (f.rows.flatMap Row.fields) with
    | error => simp [reg,safe,Bind.bind,Except.bind] at ok
    | ok => rfl

theorem declaredRows {d out : Env} {id : String} {f : Family} (transparent : Bool)
    (ok : (if transparent then declareData d id f else declare d id f) = .ok out)
    {row : Row} (mem : row ∈ f.rows) : rowClosed row = true := by
  cases h : f.rows.all rowClosed with
  | true => exact List.all_eq_true.mp h row mem
  | false =>
    have fail : ∀ b, registerFamily d id f b = .error "unbound index in result" := by
      intro b
      unfold registerFamily
      rw [h]
      rfl
    cases transparent <;> simp only [declareData,declare,fail,Bool.false_eq_true,ite_false,ite_true] at ok <;>
      contradiction

-- Definitions can capture only reusable dependencies.
def Env.extend (d : Env) (e : Entry) : E Env := do
  if d.globals.any (·.name == e.name) then throw "duplicate global"
  discard <| sortLevel (← infer d limit false [] e.binding.ty).ty
  e.binding.validate d.data
  if let .definition body := e.source then
    let p ← infer d limit true [] body
    same p.ty e.binding.ty
    for (dep,i) in d.globals.zipIdx do
      let u := p.use i
      if u.get 0 != 0 then
        unless dep.binding.mode.weight.get 0 == .many do throw "global capture"
        dep.binding.close true u
  return {d with globals := e::d.globals}

-- A declaration may only mention its own telescope and older globals.
def fixedAt (n : Nat) (a : Expr) := mapVars (restrictVars n) 0 a == a

def scopedTel : Nat → Ctx → Bool
  | _,[] => true
  | n,b::bs => fixedAt n b.ty && scopedTel (n+1) bs

def familyScoped (key : String) (f : Family) :=
  fixedAt 0 (motiveTy key f) && scopedTel 0 (f.indices.map Binder.index) &&
  f.rows.all fun row => rowClosed row && scopedTel 0 (row.fields.map (Field.binding key))

def Env.scoped (d : Env) :=
  d.globals.all (fun e => fixedAt 0 e.binding.ty) &&
  d.families.all (fun x => familyScoped x.1 x.2.2)

-- Reconstruct the declaration prefix instead of trusting the cached data
-- set or a name-to-type table. Families are closed over earlier families.
-- Internal reconstruction pass. Use audit for the full scope check.
def Env.rebuild (d : Env) (closed : Bool := true) : E Unit := do
  let mut prefixEnv : Env := {}
  unless d.data.eraseDups == d.data do throw "duplicate data claim"
  for (id,transparent,f) in d.families.reverse do
    prefixEnv ← if transparent then declareData prefixEnv id f else declare prefixEnv id f
  unless prefixEnv.data == d.data do throw "invalid data registry"
  for e in d.globals.reverse do
    if closed && !(e.source matches .definition _) then throw "unresolved input"
    prefixEnv ← prefixEnv.extend e

def Env.audit (d : Env) (closed : Bool := true) : E Unit := do
  d.rebuild closed
  unless d.scoped do throw "unbound declaration variable"

theorem Env.auditScoped {d : Env} {closed} (ok : d.audit closed = .ok ()) : d.scoped = true := by
  unfold audit at ok
  cases r : d.rebuild closed with
  | error => rw [r] at ok; contradiction
  | ok _ =>
    cases h : d.scoped with
    | true => rfl
    | false => rw [r,h] at ok; contradiction

end UK2
