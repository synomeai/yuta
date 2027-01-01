import Yuta.Kernel_Syntax

/-! What a declaration is: binders with modes, families of types with
parameters, constants without a body, and the scope of a branch. No declarative rule
computes or decides anything about a term: the checker and its proofs
are elsewhere and import this (Tests/SpecBoundary.lean). -/

namespace Yuta.Term
open YutaUsage (Grant Calls D Fits)

-- Types are scoped over the preceding bindings. A telescope is supplied
-- oldest first; the local context stores its reverse.
structure Binder where
  mode : Grant
  ty : Expr
  deriving BEq, ReflBEq, LawfulBEq, Repr

abbrev Ctx := List Binder
abbrev Uses := Nat → D
structure Info where
  ty : Expr
  use : Uses := fun _ => 0

/-- Field modes and inferred information for each alternative. -/
abbrev BranchPlans := List (List Grant × Info)

def Binder.index (a : Expr) : Binder := ⟨.index,a⟩

-- What is left of a field once a recursive result was made from it: a field
-- that may be used many times stays as it is, any other is now an index.
def keep (b : Grant) : Grant := if YutaUsage.unrestricted b then b else .index

-- A kept field is passed once with its contract. Descent gives a result under
-- the original contract, and what is left of the field.
def Binder.descend (b : Binder) (ih : Expr) : Ctx :=
  [⟨b.mode,ih⟩,⟨keep b.mode,b.ty⟩]

-- Budget for a captured variable with demand one per invocation.
def descentCost (modes : List Grant) (channel : Fin 2) :=
  (modes.map fun m => YutaUsage.rank (m.weight.get channel)).sum

-- Family identifiers refer only to earlier declarations. A direct recursive
-- position has its own syntax, with no arbitrary self occurrence in a type.
inductive Field where
  | stored (binding : Binder)
  | child (mode : Grant) (indices : List Expr)
  deriving BEq, ReflBEq, LawfulBEq
structure Row where
  fields : List Field
  result : List Expr := []
  deriving BEq, ReflBEq, LawfulBEq
structure Family where
  indices : List Expr
  rows : List Row
  deriving BEq, ReflBEq, LawfulBEq

def Field.binding (id : String) : Field → Binder
  | .stored b => b
  | .child mode xs => ⟨mode,.fam id xs⟩

def motiveTy (id : String) (f : Family) (l : Nat := 0) : Expr :=
  let xs := (List.range f.indices.length).reverse.map Expr.var
  f.indices.foldr (Expr.pi .many .index)
    (.pi .many .index (.fam id xs) (.univ l))

-- The checker and Rows adapter use the same scoped expansion.
structure Branch where
  ctx : Ctx := []
  originals : List Expr := []
  slots : List Expr := []
  recursive : List Grant := []

def Branch.push (s : Branch) (added : Ctx) (recModes : List Grant) : Branch :=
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

def Branch.goal (scope : Branch) (id : String) (j : Nat) (row : Row) (m : Expr) : Expr :=
  apps (lift scope.ctx.length m)
    (row.result.map (subst scope.originals) ++ [.intro id j scope.originals.reverse])

def Branch.expected (scope : Branch) (id : String) (j : Nat) (row : Row) (m : Expr) : Expr :=
  scope.ctx.foldl (fun t b => .pi .once b.mode b.ty t) (scope.goal id j row m)

-- With linear external capture the branch demand plus the weighted cost of
-- descents must be exactly one on every branch. All-zero is also safe.
def cost (plans : BranchPlans) (i : Nat) (c : Fin 2) : YutaUsage.Q :=
  if plans.all (fun (_,p) => (p.use i).get c == 0) then 0
  else if plans.all (fun (bs,p) => YutaUsage.rank ((p.use i).get c) + descentCost bs c == 1)
    then 1 else .many

def charge (plans : BranchPlans) (i : Nat) : D :=
  let l := cost plans i 0
  let r := cost plans i 1
  if h : YutaUsage.rank r ≤ YutaUsage.rank l then YutaUsage.pair l r h
  else (Grant.reuse).weight

-- Fix a declaration under the projection onto its own telescope.
def restrictVars (n d i : Nat) : Expr :=
  if i < n then .var (i+d) else .univ 0

def rowClosed (row : Row) := row.result.all fun t =>
  mapVars (restrictVars row.fields.length) 0 t == t

-- A declaration may only mention its own telescope and older globals.
def fixedAt (n : Nat) (a : Expr) := mapVars (restrictVars n) 0 a == a

def scopedTel : Nat → Ctx → Bool
  | _,[] => true
  | n,b::bs => fixedAt n b.ty && scopedTel (n+1) bs

def familyScoped (key : String) (f : Family) :=
  scopedTel 0 (f.indices.map Binder.index) &&
  f.rows.all fun row => rowClosed row && scopedTel 0 (row.fields.map (Field.binding key))

end Yuta.Term

namespace Yuta.Typing
open Yuta.Term
open YutaUsage (Grant Calls D Fits)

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
  deriving BEq, ReflBEq, LawfulBEq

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

/-- The binders of a branch whose parameters are `ps`. -/
def branchScope (n : Nat) (key : String) (ps : List Expr) (row : Row) (bits : List Bool) (m : Expr) : E Branch := do
  unless bits.take n == List.replicate n false && bits.length == row.fields.length do throw "route length"
  grow key m {originals := ps.reverse} (row.fields.drop n) (bits.drop n)

/-- The type of a motive, with the parameters as variables. -/
def motiveTy (key : String) (f : Decl) (l : Nat) : Expr :=
  let xs := (List.range f.shape.indices.length).reverse.map Expr.var
  (f.shape.indices.drop f.params).foldr (Expr.pi .many .index) (.pi .many .index (.fam key xs) (.univ l))

/-- Functions into `t` that are handed the parameters `ps`, of types `Ps`, once more. -/
def given (k : Calls) : (seen Ps ps : List Expr) → Expr → Expr
  | seen,P::Ps,p::ps,t => .pi k .index (subst seen P) (lift 1 (given k (p::seen) Ps ps t))
  | _,_,_,t => t

/-- The family without its constructors, while its own fields are checked. -/
def Decl.header (f : Decl) : Decl := {f with shape := ⟨f.shape.indices,[]⟩}

end Yuta.Typing
