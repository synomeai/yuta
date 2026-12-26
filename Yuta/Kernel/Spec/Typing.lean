import Yuta.Kernel.Spec.Reduction

/-! The typing rules for families with parameters and constants without a body,
without a checker, and what is asked of a table of declarations. A visible body
unfolds before these rules are used. -/

namespace UK3
open UK2

abbrev Cases := List ((Row × Nat) × List Bool × Expr)

end UK3

namespace Param
open UK2 UK3 Expr

/-- `n` binders that nobody uses. A motive and a branch are handed the
parameters again, and what they do may not depend on that copy. -/
inductive Idle : Nat → Expr → Prop where
  | zero : Idle 0 t
  | succ : Idle n t → Idle (n+1) (.lam k b a (lift 1 t))

mutual
inductive Types (d : Sig) : Ctx → Expr → Expr → Prop where
  | var : g[i]? = some b → Types d g (.var i) (lift (i+1) b.ty)
  | global : d.hole? key = some c → Types d g (.global key) c.binding.ty
  | univ : Types d g (.univ l) (.univ (l+1))
  | pi : Types d g a (.univ l) → Types d (⟨b,a⟩::g) e (.univ r) → Types d g (.pi k b a e) (.univ (max l r))
  | sigma : Types d g a (.univ l) → Types d (⟨b,a⟩::g) e (.univ r) → Types d g (.sigma b c a e) (.univ (max l r))
  | lam : Types d g a (.univ l) → Types d (⟨b,a⟩::g) e u → Types d g (.lam k b a e) (.pi k b a u)
  | app : Types d g f ty → Join ty (.pi k b a e) → Insts d g [] [⟨b,a⟩] [x] → Types d g (.app f x) (UK2.subst [x] e)
  | pack : Types d g s (.univ l) → Join s (.sigma b c a e) → Insts d g [] [⟨b,a⟩,⟨c,e⟩] [x,y] → Types d g (.pack s x y) s
  | split : Types d g x ty → Join ty (.sigma b c a u) → Types d (.index ty::g) m (.univ l) →
      Types d (⟨c,u⟩::⟨b,a⟩::g) e (exposePair ty m) → Types d g (.split x m e) (UK2.subst [x] m)
  | fam : d.find key = some f → Insts d g [] (f.shape.indices.map Binder.index) xs → Types d g (.fam key xs) (.univ 0)
  | intro : d.find key = some f → f.shape.rows[j]? = some row → Insts d g [] (row.fields.map (Field.binding key)) xs →
      Types d g (.intro key j xs) (.fam key (row.result.map (UK2.subst xs.reverse)))
  /-- The parameters `ps` are read from the type of the subject. -/
  | elim : d.find key = some f → routes.length = f.shape.rows.length → bs.length = f.shape.rows.length →
      Types d g x ty → Join ty (.fam key ix) → (ix.take f.params).length = f.params →
      Idle f.params m → Types d g m (given .many [] (f.shape.indices.take f.params) (ix.take f.params) (UK2.subst (ix.take f.params).reverse (motiveTy key f l))) →
      Arms d g f.params (f.shape.indices.take f.params) key (ix.take f.params) m (f.shape.rows.zipIdx.zip (routes.zip bs)) →
      Types d g (.elim key routes m bs x) (apps m (ix ++ [x]))
  | conv : Types d g t a → Join a b → Types d g t b
inductive Insts (d : Sig) : Ctx → List Expr → Ctx → List Expr → Prop where
  | nil : Insts d g seen [] []
  | cons : Types d g x (UK2.subst seen b.ty) → Insts d g (x::seen) bs xs → Insts d g seen (b::bs) (x::xs)
inductive Arms (d : Sig) : Ctx → Nat → List Expr → String → List Expr → Expr → Cases → Prop where
  | empty : Arms d g n Ps key ps m []
  | branch : branchScope n key ps row bits m = .ok s → Idle n arm → Types d g arm (given .once [] Ps ps (s.expected key j row m)) →
      Arms d g n Ps key ps m rest → Arms d g n Ps key ps m (((row,j),bits,arm)::rest)
end

inductive Formed (d : Sig) : Ctx → Prop where
  | nil : Formed d []
  | cons : Formed d g → Types d g b.ty (.univ l) → Formed d (b::g)

def Fresh (d : Sig) (k : String) := k ≠ self ∧ d.find k = none ∧ d.hole? k = none

/-- Declarations only mention their own telescope. -/
structure Tidy (d : Sig) : Prop where
  consts : ∀ k c, d.hole? k = some c → fixedAt 0 c.binding.ty = true
  fams : ∀ k f, d.find k = some f → uniform f.params f.shape = true ∧ familyScoped k f.shape = true

def TypeOf (d : Sig) (g : Ctx) (a : Expr) := ∃ l, Types d g a (.univ l)

/-- The types of a telescope at any values. -/
def Telescope (d : Sig) (g : Ctx) : List Expr → Ctx → Prop
  | _,[] => True
  | seen,b::bs => TypeOf d g (UK2.subst seen b.ty) ∧ ∀ x, Types d g x (UK2.subst seen b.ty) → Telescope d g (x::seen) bs

/-- A motive at the parameters `ps`. -/
abbrev Decl.motive (f : Decl) (k : String) (ps : List Expr) (l : Nat) : Expr :=
  given .many [] (f.shape.indices.take f.params) ps (UK2.subst ps.reverse (motiveTy k f l))
abbrev Decl.arm (f : Decl) (k : String) (ps : List Expr) (s : Branch) (j : Nat) (r : Row) (m : Expr) : Expr :=
  given .once [] (f.shape.indices.take f.params) ps (s.expected k j r m)

structure Schema (d : Sig) : Prop where
  consts : ∀ g k c, d.hole? k = some c → TypeOf d g c.binding.ty
  indices : ∀ g k f, d.find k = some f → Telescope d g [] (f.shape.indices.map Binder.index)
  fields : ∀ g k f, d.find k = some f → ∀ r ∈ f.shape.rows, Telescope d g [] (r.fields.map (Field.binding k))
  result : ∀ g k f, d.find k = some f → ∀ r ∈ f.shape.rows, ∀ xs, Insts d g [] (r.fields.map (Field.binding k)) xs →
    TypeOf d g (.fam k (r.result.map (UK2.subst xs.reverse)))
  motive : ∀ g k f, d.find k = some f → ∀ ps, Insts d g [] ((f.shape.indices.take f.params).map Binder.index) ps → ∀ l,
    TypeOf d g (f.motive k ps l)
  arm : ∀ g k f, Formed d g → d.find k = some f → ∀ ps, Insts d g [] ((f.shape.indices.take f.params).map Binder.index) ps →
    ∀ m l, Types d g m (f.motive k ps l) → ∀ r i, f.shape.rows[i]? = some r → ∀ bits s, branchScope f.params k ps r bits m = .ok s →
    TypeOf d g (f.arm k ps s i r m)
  target : ∀ g k f, d.find k = some f → ∀ m l x ix, Types d g m (f.motive k (ix.take f.params) l) →
    TypeOf d g (.fam k ix) → Types d g x (.fam k ix) → TypeOf d g (apps m (ix ++ [x]))

/-- What the decision needs to know of the declarations. -/
structure Ready (d : Sig) : Prop where
  tidy : Tidy d
  strong : ∀ {g t a}, Formed d g → Types d g t a → SN t
  schema : Schema d

end Param
