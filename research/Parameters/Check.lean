import research.UK2.Check

/-! Families with parameters: `data D (Δ) : Ix → Type`, tried outside the
kernel. The syntax and every reduction stay those of UK2. A parameter is a
leading index that no constructor changes. So `intro` carries the parameters,
and a branch and a motive receive them again, as arguments that they may not
use: `elim` keeps the parameters fixed. Only the types of parameters may live above `Type`. -/
namespace Param
open UK2
open YutaUsage (Mode Calls D Fits)

/-- The name of the family while its own fields are checked. It is a type of
which nothing is known, and no declaration may take this name. -/
def self := ""

structure Decl where
  name : String
  /-- How many of the indices are parameters. -/
  params : Nat
  /-- `some S`: values may be copied whenever the values of each parameter in `S` may. -/
  share : Option (List Nat)
  shape : Family
  deriving BEq

abbrev Table := List Decl
def Table.find (d : Table) (k : String) : Option Decl := d.find? (·.name == k)

/-- A constant without a body. `share = some n`: its values at `n` arguments may be copied. -/
structure Const where
  name : String
  binding : Binder
  share : Option Nat := none
  deriving BEq

/-- What a column declares. The order of a column matters only to `Declared`. -/
structure Sig where
  fams : Table := []
  holes : List Const := []
def Sig.find (d : Sig) (k : String) : Option Decl := d.fams.find k
def Sig.hole? (d : Sig) (k : String) : Option Const := d.holes.find? (·.name == k)
def Sig.data (d : Sig) (f : Decl) : Sig := {d with fams := f::d.fams}
def Sig.const (d : Sig) (c : Const) : Sig := {d with holes := c::d.holes}
instance : Coe Table Sig := ⟨fun d => {fams := d}⟩

def family (d : Sig) (k : String) : E Decl := match d.find k with
  | some f => .ok f
  | none => .error s!"unknown family {k}"

/-- Parameters seen from under `depth` own fields, oldest first. -/
def paramVars (n depth : Nat) : List Expr := (List.range n).reverse.map fun i => .var (i+depth)

/-- Every constructor and every direct child keeps the parameters. -/
def uniformFields (n : Nat) : Nat → List Field → Bool
  | _,[] => true
  | d,.stored _::fs => uniformFields n (d+1) fs
  | d,.child _ ix::fs => ix.take n == paramVars n d && uniformFields n (d+1) fs
def isParams : List Expr → List Field → Bool
  | [],[] => true
  | a::as,.stored b::fs => decide (b.mode = .index) && b.ty == a && isParams as fs
  | _,_ => false
def uniform (n : Nat) (f : Family) : Bool := n ≤ f.indices.length && f.rows.all fun r =>
  isParams (f.indices.take n) (r.fields.take n) &&
  uniformFields n 0 (r.fields.drop n) && r.result.take n == paramVars n (r.fields.length-n)

def claimed (d : Sig) : Nat → Expr → Bool
  | n,.app f _ => claimed d (n+1) f
  | n,.global k => match d.hole? k with | some c => c.share == some n | none => false
  | _,_ => false

/-- May values of this type be copied? `free i` says so for a type variable. -/
def shares (d : Sig) (fuel : Nat) (free : Nat → Bool) : Expr → Bool := match fuel with
  | 0 => fun _ => false
  | n+1 => fun
    | .univ _ | .pi .many .. => true
    | .var i => free i
    | .fam k xs => match (d.find k).bind Decl.share with
      | some ps => ps.all fun i => (xs[i]?.map (shares d n free)).getD false
      | none => false
    | .sigma b c a e => (b == .index || shares d n free a) &&
        (c == .index || shares d n (fun i => i != 0 && free (i-1)) e)
    | t => claimed d 0 t

def validate (d : Sig) (b : Binder) : E Unit := do
  if b.mode == .pass .reuse || b.mode == .pass .ghostReuse then
    unless shares d limit (fun _ => false) (← compute b.ty) do throw "sharing requires evidence"

/-- The binders of a branch whose parameters are `ps`. -/
def branchScope (n : Nat) (key : String) (ps : List Expr) (row : Row) (bits : List Bool) (m : Expr) : E Branch := do
  unless bits.take n == List.replicate n false && bits.length == row.fields.length do throw "route length"
  grow key m {originals := ps.reverse} (row.fields.drop n) (bits.drop n)

/-- The type of a motive, with the parameters as variables. -/
def motiveTy (key : String) (f : Decl) (l : Nat) : Expr :=
  let xs := (List.range f.shape.indices.length).reverse.map Expr.var
  (f.shape.indices.drop f.params).foldr (Expr.pi .many .index) (.pi .many .index (.fam key xs) (.univ l))

/-- Motives and branches begin with one erased binder for each parameter and
never use it: `n` binders off, with their types. -/
def unwrap : Nat → Expr → E (List Expr × Expr)
  | 0,t => .ok ([],t)
  | n+1,.lam _ .index a t => do
    let t' := subst [.univ 0] t
    unless lift 1 t' == t do throw "a parameter is used through its binder"
    let (as,b) ← unwrap n t'
    return (a::as,b)
  | _,_ => .error "expected a binder for each parameter"

/-- Those binders have the types `Ps` of the parameters `ps`. -/
def binders (sortOf : Expr → E Nat) : (seen Ps ps as : List Expr) → E Unit
  | _,[],[],[] => return
  | seen,P::Ps,p::ps,a::as => do
    discard <| sortOf a
    same a (subst seen P)
    binders sortOf (p::seen) Ps ps as
  | _,_,_,_ => throw "arity"

/-- What stands under those binders. -/
def bare (sortOf : Expr → E Nat) (Ps ps : List Expr) (t : Expr) : E Expr := do
  let (as,b) ← unwrap Ps.length t
  binders sortOf [] Ps ps as
  return b

def infer (d : Sig) : Nat → Bool → Ctx → Expr → E Info
  | 0,_,_,_ => throw checkingExhausted
  | n+1,active,g,t => do
    let go := infer d n
    let check := go active g
    let args := checkArgs (fun live => go live g) active
    let sortOf := fun ctx a => do sortLevel (← go false ctx a).ty
    match t with
    | .var i =>
      let some binding := g[i]? | throw "unbound index"
      return ⟨lift (i+1) binding.ty, fun j => if active && i == j then 1 else 0⟩
    | .global k =>
      let some c := d.hole? k | throw "unknown global"
      return ⟨c.binding.ty,fun j => if active && j == g.length + d.holes.findIdx (·.name == k) then 1 else 0⟩
    | .univ l => return {ty := .univ (l+1)}
    | .pi _ b a e | .sigma b _ a e =>
      let l ← sortOf g a
      validate d ⟨b,a⟩
      let r ← sortOf (⟨b,a⟩::g) e
      if let .sigma _ c .. := t then validate d ⟨c,e⟩
      return {ty := .univ (max l r)}
    | .lam k b a e =>
      discard <| sortOf g a
      validate d ⟨b,a⟩
      let p ← go active (⟨b,a⟩::g) e
      (Binder.mk b a).close active (p.use 0)
      if active && k == .many then
        for (binding,i) in (g ++ d.holes.map Const.binding).zipIdx do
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
      discard <| checkArgs (fun live => go live g) false (f.shape.indices.map Binder.index) xs
      return {ty := .univ 0}
    | .intro id j xs =>
      let f ← family d id
      let some row := f.shape.rows[j]? | throw "invalid constructor"
      let u ← args (row.fields.map (Field.binding id)) xs
      return ⟨.fam id (row.result.map (subst xs.reverse)),u⟩
    | .elim id routes m bs x =>
      let f ← family d id
      unless routes.length == f.shape.rows.length && bs.length == f.shape.rows.length do throw "coverage"
      let p ← check x
      let .fam k ix ← compute p.ty | throw "expected family"
      unless k == id do throw "wrong subject"
      let ps := ix.take f.params
      unless ps.length == f.params do throw "arity"
      let bare := bare (sortOf g) (f.shape.indices.take f.params) ps
      let land ← compute (← go false g (← bare m)).ty
      same land (subst ps.reverse (motiveTy id f (motiveLevel land)))
      let plans ← ((f.shape.rows.zipIdx).zip (routes.zip bs)).mapM fun ((row,j),(bits,b)) => do
        let scope ← branchScope f.params id ps row bits m
        let q ← check (← bare b)
        same q.ty (scope.expected id j row m)
        return (scope.recursive,q)
      return ⟨apps m (ix ++ [x]),fun i => p.use i + charge plans i⟩

/-- Conditions left out, to see that the search notices. -/
inductive Mutation where | none | uniform | small | share | stored
  deriving BEq

def isType (d : Sig) (g : Ctx) (a : Expr) (small : Bool) (why : String) : E Unit := do
  let l ← sortLevel (← infer d limit false g a).ty
  unless !small || l == 0 do throw why

/-- The types of the parameters, then those of the indices. -/
def telescope (d : Sig) (small : Bool) : Ctx → List Expr → E Unit
  | _,[] => .ok ()
  | g,a::as => do
    isType d g a small "an index lives above Type"
    telescope d small (.index a::g) as

/-- The fields of one constructor after the parameters, `i` binders deep. -/
def fields (d : Sig) (f : Decl) (mu : Mutation) (result : List Expr) : Nat → Ctx → List Field → E Unit
  | _,g,[] => discard <| checkArgs (fun live => infer d limit live g) false (f.shape.indices.map Binder.index) result
  | i,g,x::fs => do
    let b := x.binding self
    match x with
    | .stored b => isType d g b.ty (mu != .small) "a field lives above Type"
    | .child _ ix => discard <| checkArgs (fun live => infer d limit live g) false (f.shape.indices.map Binder.index) ix
    let d' := d.data {f with name := self}
    validate d' b
    if f.share.isSome && b.mode != .index && mu != .stored then
      -- Under `i` binders, parameter `j` is variable `i-1-j`.
      let free := fun v => v < i && i-1-v < f.params && (f.share.getD []).contains (i-1-v)
      unless shares d' limit free (← compute b.ty) do throw "opaque resource in data"
    fields d f mu result (i+1) (b::g) fs

def context (n : Nat) (f : Family) : Ctx := ((f.indices.take n).map Binder.index).reverse

def taken (d : Sig) (k : String) : Bool := k == self || (d.find k).isSome || (d.hole? k).isSome

def accept (d : Sig) (f : Decl) (mu : Mutation := .none) : E Unit := do
  if taken d f.name then throw "name is taken"
  unless mu == .uniform || uniform f.params f.shape do throw "a parameter changes"
  unless familyScoped f.name f.shape do throw "unbound variable"
  let n := f.params
  telescope d false [] (f.shape.indices.take n)
  telescope d (mu != .small) (context n f.shape) (f.shape.indices.drop n)
  if let some s := f.share then unless s.all (· < n) do throw "sharing names a parameter"
  f.shape.rows.forM fun row => fields d f mu row.result n (context n f.shape) (row.fields.drop n)

def add (d : Sig) (f : Decl) (mu : Mutation := .none) : E Sig := do accept d f mu; return d.data f

/-- `n` more arguments make a type of `Type`. -/
def former : Nat → Expr → Bool
  | 0,.univ 0 => true
  | n+1,.pi _ _ _ t => former n t
  | _,_ => false

def assume (d : Sig) (c : Const) : E Sig := do
  if taken d c.name then throw "name is taken"
  unless fixedAt 0 c.binding.ty do throw "unbound variable"
  isType d [] c.binding.ty false ""
  validate d c.binding
  if let some n := c.share then unless former n (← compute c.binding.ty) do throw "only a type can be shared"
  return d.const c
end Param
