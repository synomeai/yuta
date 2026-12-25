import research.UK2.Check

/-! Families with parameters: `data D (Δ) : Ix → Type`, tried outside the
kernel. The syntax and every reduction stay those of UK2. A parameter is a
leading index that no constructor changes. So `intro` carries the parameters,
and a branch receives them again as arguments that it has no reason to use.
Only their types may live above `Type`, because `elim` keeps them fixed. -/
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
def family (d : Table) (k : String) : E Decl := match d.find k with
  | some f => .ok f
  | none => .error s!"unknown family {k}"

/-- Parameters seen from under `depth` own fields, oldest first. -/
def paramVars (n depth : Nat) : List Expr := (List.range n).reverse.map fun i => .var (i+depth)

/-- Every constructor and every direct child keeps the parameters. -/
def uniformFields (n : Nat) : Nat → List Field → Bool
  | _,[] => true
  | d,.stored _::fs => uniformFields n (d+1) fs
  | d,.child _ ix::fs => ix.take n == paramVars n d && uniformFields n (d+1) fs
def uniform (n : Nat) (f : Family) : Bool := n ≤ f.indices.length && f.rows.all fun r =>
  r.fields.take n == (f.indices.take n).map (fun a => .stored (.index a)) &&
  uniformFields n 0 (r.fields.drop n) && r.result.take n == paramVars n (r.fields.length-n)

/-- May values of this type be copied? `free i` says so for a type variable. -/
def shares (d : Table) (fuel : Nat) (free : Nat → Bool) : Expr → Bool := match fuel with
  | 0 => fun _ => false
  | n+1 => fun
    | .univ _ | .pi .many .. => true
    | .var i => free i
    | .fam k xs => match (d.find k).bind Decl.share with
      | some ps => ps.all fun i => (xs[i]?.map (shares d n free)).getD false
      | none => false
    | .sigma b c a e => (b == .index || shares d n free a) &&
        (c == .index || shares d n (fun i => i != 0 && free (i-1)) e)
    | _ => false

def validate (d : Table) (b : Binder) : E Unit := do
  if b.mode == .pass .reuse || b.mode == .pass .ghostReuse then
    unless shares d limit (fun _ => false) (← compute b.ty) do throw "sharing requires evidence"

/-- A binding whose value is already fixed: its binder is there, unused. -/
def Branch.fix (s : Branch) (b : Binder) (p : Expr) : Branch :=
  {ctx := s.arg b :: s.ctx
   originals := lift (s.ctx.length+1) p :: s.originals.map (lift 1)
   slots := s.slots.map (lift 1) ++ [.var 0]
   recursive := s.recursive}

def start : Branch → List Binder → List Expr → E Branch
  | s,[],[] => .ok s
  | s,b::bs,p::ps => start (Branch.fix s b p) bs ps
  | _,_,_ => .error "parameters"

/-- The binders of a branch whose parameters are `ps`. -/
def branchScope (n : Nat) (key : String) (ps : List Expr) (row : Row) (bits : List Bool) (m : Expr) : E Branch := do
  let s ← start {} ((row.fields.take n).map (Field.binding key)) ps
  unless bits.take n == List.replicate n false && bits.length == row.fields.length do throw "route length"
  grow key m s (row.fields.drop n) (bits.drop n)

/-- The type of a motive whose parameters are `ps`. -/
def motiveTy (key : String) (f : Decl) (ps : List Expr) (l : Nat) : E Expr := do
  let s ← start {} ((f.shape.indices.take f.params).map .index) ps
  let s := (f.shape.indices.drop f.params).foldl (fun s a => s.push [s.arg (.index a)] []) s
  return (Binder.index (.fam key s.originals.reverse) :: s.ctx).foldl (fun t b => .pi .many b.mode b.ty t) (.univ l)

def infer (d : Table) : Nat → Bool → Ctx → Expr → E Info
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
    | .global _ => throw "unknown global"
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
        for (binding,i) in g.zipIdx do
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
      let land ← compute (← go false g m).ty
      same land (← motiveTy id f ps (motiveLevel land))
      let plans ← ((f.shape.rows.zipIdx).zip (routes.zip bs)).mapM fun ((row,j),(bits,b)) => do
        let scope ← branchScope f.params id ps row bits m
        let q ← check b
        same q.ty (scope.expected id j row m)
        return (scope.recursive,q)
      return ⟨apps m (ix ++ [x]),fun i => p.use i + charge plans i⟩

/-- Conditions left out, to see that the search notices. -/
inductive Mutation where | none | uniform | small | share | stored
  deriving BEq

def accept (d : Table) (f : Decl) (mu : Mutation := .none) : E Unit := do
  if f.name == self || (d.find f.name).isSome then throw "name is taken"
  unless mu == .uniform || uniform f.params f.shape do throw "a parameter changes"
  unless familyScoped f.name f.shape do throw "unbound variable"
  let n := f.params
  let mut g : Ctx := []
  for (a,i) in f.shape.indices.zipIdx do
    let l ← sortLevel (← infer d limit false g a).ty
    unless i < n || l == 0 || mu == .small do throw "an index lives above Type"
    g := .index a::g
  if let some s := f.share then unless s.all (· < n) do throw "sharing names a parameter"
  let d' : Table := {f with name := self}::d
  for row in f.shape.rows do
    let mut h : Ctx := []
    for (x,i) in row.fields.zipIdx do
      -- Under `i` fields, parameter `j` is variable `i-1-j`.
      let free := fun v => v < i && ((f.share.getD []).contains (i-1-v)) && i-1-v < n
      let b := x.binding self
      match x with
      | .stored _ =>
        let l ← sortLevel (← infer d limit false h b.ty).ty
        unless i < n || l == 0 || mu == .small do throw "a field lives above Type"
      | .child _ ix => discard <| checkArgs (fun live => infer d limit live h) false (f.shape.indices.map Binder.index) ix
      validate d' b
      if f.share.isSome && b.mode != .index && mu != .stored then
        unless shares d' limit free (← compute b.ty) do throw "opaque resource in data"
      h := b::h
    discard <| checkArgs (fun live => infer d limit live h) false (f.shape.indices.map Binder.index) row.result

def add (d : Table) (f : Decl) (mu : Mutation := .none) : E Table := do accept d f mu; return f::d
end Param
