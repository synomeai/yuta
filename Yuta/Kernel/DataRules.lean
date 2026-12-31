import Yuta.Kernel.Terms

/-! Which families may be declared. A declaration is closed: what it uses of a
Spec is a parameter, and a parameter may be marked. The fields are checked with
the family known by its header. -/

namespace Yuta.Decision.Total
open Yuta.Term

-- An unfinished family cannot be named inside a stored type, index or method.
def avoids (k : String) : Expr → Bool
  | .univ _ | .var _ | .global _ => true
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => avoids k a && avoids k t
  | .pack a x y | .split a x y => avoids k a && avoids k x && avoids k y
  | .fam l xs | .intro l _ xs => k != l && (xs.map (avoids k)).all id
  | .elim l _ m bs x => k != l && avoids k m && (bs.map (avoids k)).all id && avoids k x

def earlier (k : String) (xs : List Expr) := (xs.map (avoids k)).all id

end Yuta.Decision.Total

namespace Yuta.Typing
open Yuta.Term

/-- Under `i` binders, parameter `j` is variable `i-1-j`. A family that claims
`share = some S` assumes this much of its parameters. -/
def granted (f : Decl) (i v : Nat) : Bool :=
  v < i && i-1-v < f.params && (f.share.getD []).contains (i-1-v)

end Yuta.Typing

namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Expr Yuta.Typing
open YutaUsage (Mode Fits Calls)
open Yuta.Decision.Total (earlier)

/-- A type as it is stored, with every visible body in its place. -/
def still (a : Expr) : Expr := place .var a

/-- A context without bodies. -/
def over (g : Ctx) : Scope := ⟨g.map Binder.mode,g,.var⟩

def TypeW (D : Fams) (g : Ctx) (a : Expr) := TypeOf D.sig g (still a) ∧ ∃ u, Admit D (over g) false a u
def SmallW (D : Fams) (g : Ctx) (a : Expr) := Types D.sig g (still a) (.univ 0) ∧ ∃ u, Admit D (over g) false a u

def pmode (need : List Nat) (i : Nat) : Mode := if i ∈ need then .copied else .index

def ParamsW (D : Fams) (need : List Nat) : Nat → Ctx → List Expr → Prop
  | _,_,[] => True
  | i,g,a::as => TypeW D g a ∧ ParamsW D need (i+1) (⟨pmode need i,still a⟩::g) as
def IndexW (D : Fams) : Ctx → List Expr → Prop
  | _,[] => True
  | g,a::as => SmallW D g a ∧ IndexW D (.index (still a)::g) as

/-- The parameters, in `context`, with their marks. -/
def paramCtx (need : List Nat) : Nat → Ctx → List Expr → Ctx
  | _,g,[] => g
  | i,g,a::as => paramCtx need (i+1) (⟨pmode need i,still a⟩::g) as

def Field.still : Field → Field
  | .stored b => .stored ⟨b.mode,Yuta.Admission.still b.ty⟩
  | .child m ix => .child m (ix.map Yuta.Admission.still)
def rowStill (r : Row) : Row := {r with fields := r.fields.map Field.still, result := r.result.map still}
/-- The declaration as it is stored. -/
def declStill (f : Decl) : Decl := {f with shape := ⟨f.shape.indices.map still,f.shape.rows.map rowStill⟩}

/-- Under `i` binders parameter `j` is variable `i-1-j`. A family that claims
`share = some S` assumes this much of its parameters, and what is marked. -/
def allowed (f : Decl) (i : Nat) (g : Ctx) (v : Nat) : Bool := granted f i v || marks g v

def FieldW (D : Fams) (f : Decl) (i : Nat) (g : Ctx) (b : Binder) :=
  Asks D.sig g ⟨b.mode,still b.ty⟩ ∧ (f.share.isSome = true → b.mode.consumes = true → Copyable D.sig (allowed f i g) (still b.ty))

/-- A field does not name the family other than as the type of a child, and a
child is never marked. -/
def QuietW (k : String) : Field → Prop
  | .stored b => Yuta.Decision.Total.avoids k (still b.ty) = true
  | .child m ix => earlier k (ix.map still) = true ∧ m ≠ .copied

def RowW (D : Fams) (f : Decl) (result : List Expr) : Nat → Ctx → List Field → Prop
  | _,g,[] => earlier f.name (result.map still) = true ∧ SmallW D g (.fam f.name result)
  | i,g,a::fs => QuietW f.name a ∧ SmallW D g (a.binding f.name).ty ∧ FieldW D f i g (a.binding f.name) ∧
      RowW D f result (i+1) (⟨(a.binding f.name).mode,still (a.binding f.name).ty⟩::g) fs

/-- The table while the fields of `f` are checked, and after. -/
def Fams.opened (D : Fams) (f : Decl) (need : List Nat) : Fams :=
  ⟨D.sig.data (declStill f).header,fun k => if k = f.name then need else D.need k⟩
def Fams.push (D : Fams) (f : Decl) (need : List Nat) : Fams :=
  ⟨D.sig.data (declStill f),fun k => if k = f.name then need else D.need k⟩

def HeadW (D : Fams) (f : Decl) (need : List Nat) :=
  Fresh D.sig f.name ∧ uniform f.params (declStill f).shape = true ∧ familyScoped f.name (declStill f).shape = true ∧
  (∀ s, f.share = some s → ∀ i ∈ s, i < f.params) ∧ (∀ i ∈ need, i < f.params) ∧
  ParamsW D need 0 [] (f.shape.indices.take f.params) ∧
  IndexW D (paramCtx need 0 [] (f.shape.indices.take f.params)) (f.shape.indices.drop f.params)

def DataOK (D : Fams) (f : Decl) (need : List Nat) := HeadW D f need ∧
  ∀ r ∈ f.shape.rows, RowW (D.opened f need) f r.result f.params (paramCtx need 0 [] (f.shape.indices.take f.params)) (r.fields.drop f.params)

/-- The table that was checked. -/
inductive Tabled : Fams → Prop where
  | nil : Tabled {sig := {}}
  | push : Tabled D → DataOK D f need → Tabled (D.push f need)

end Yuta.Admission
