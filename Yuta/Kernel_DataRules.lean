import Yuta.Kernel_Terms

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
open YutaUsage (Grant Fits Calls)
open Yuta.Decision.Total (earlier)

/-- A type as it is stored, with every visible body in its place. -/
def still (a : Expr) : Expr := place .var a

/-- A context without bodies. -/
def over (g : Ctx) : Scope := ⟨g.map Binder.mode,g,.var⟩

/-- The variable premises of a declaration. The scope and liveness of
stored types are fixed by the common rules. -/
structure DataPolicy where
  admits : Fams → Scope → Bool → Expr → Uses → Prop
  asks : Sig → Ctx → Binder → Prop
  copies : Sig → (Nat → Bool) → Expr → Prop

noncomputable abbrev DataPolicy.standard : DataPolicy := ⟨Admit, Asks, Copyable⟩

def TypeW (D : Fams) (g : Ctx) (a : Expr) (p : DataPolicy := .standard) :=
  TypeOf D.sig g (still a) ∧ ∃ u, p.admits D (over g) false a u

def SmallW (D : Fams) (g : Ctx) (a : Expr) (p : DataPolicy := .standard) :=
  Types D.sig g (still a) (.univ 0) ∧ ∃ u, p.admits D (over g) false a u

def pmode (need : List Nat) (i : Nat) : Grant := if i ∈ need then .copied else .index

def ParamsW (D : Fams) (need : List Nat) (i : Nat) (g : Ctx) (as : List Expr)
    (p : DataPolicy := .standard) : Prop :=
  match as with
  | [] => True
  | a::rest => TypeW D g a p ∧ ParamsW D need (i+1) (⟨pmode need i,still a⟩::g) rest p

def IndexW (D : Fams) (g : Ctx) (as : List Expr) (p : DataPolicy := .standard) : Prop :=
  match as with
  | [] => True
  | a::rest => SmallW D g a p ∧ IndexW D (.index (still a)::g) rest p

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

def FieldW (D : Fams) (f : Decl) (i : Nat) (g : Ctx) (b : Binder) (p : DataPolicy := .standard) :=
  p.asks D.sig g ⟨b.mode,still b.ty⟩ ∧ (f.share.isSome = true → b.mode.consumes = true → p.copies D.sig (allowed f i g) (still b.ty))

/-- A field does not name the family other than as the type of a child, and a
child is never marked. -/
def QuietW (k : String) : Field → Prop
  | .stored b => Yuta.Decision.Total.avoids k (still b.ty) = true
  | .child m ix => earlier k (ix.map still) = true ∧ m ≠ .copied

def RowW (D : Fams) (f : Decl) (result : List Expr) (i : Nat) (g : Ctx) (fs : List Field)
    (p : DataPolicy := .standard) : Prop :=
  match fs with
  | [] => earlier f.name (result.map still) = true ∧ SmallW D g (.fam f.name result) p
  | a::rest =>
    let b := a.binding f.name
    QuietW f.name a ∧ SmallW D g b.ty p ∧ FieldW D f i g b p ∧
      RowW D f result (i+1) (⟨b.mode,still b.ty⟩::g) rest p

/-- The table while the fields of `f` are checked, and after. -/
def Fams.opened (D : Fams) (f : Decl) (need : List Nat) : Fams :=
  ⟨D.sig.data (declStill f).header,fun k => if k = f.name then need else D.need k⟩
def Fams.push (D : Fams) (f : Decl) (need : List Nat) : Fams :=
  ⟨D.sig.data (declStill f),fun k => if k = f.name then need else D.need k⟩

def HeadW (D : Fams) (f : Decl) (need : List Nat) (p : DataPolicy := .standard) :=
  Fresh D.sig f.name ∧ uniform f.params (declStill f).shape = true ∧ familyScoped f.name (declStill f).shape = true ∧
  (∀ s, f.share = some s → ∀ i ∈ s, i < f.params) ∧ (∀ i ∈ need, i < f.params) ∧
  ParamsW D need 0 [] (f.shape.indices.take f.params) p ∧
  IndexW D (paramCtx need 0 [] (f.shape.indices.take f.params)) (f.shape.indices.drop f.params) p

def DataOK (D : Fams) (f : Decl) (need : List Nat) (p : DataPolicy := .standard) := HeadW D f need p ∧
  ∀ r ∈ f.shape.rows, RowW (D.opened f need) f r.result f.params (paramCtx need 0 [] (f.shape.indices.take f.params)) (r.fields.drop f.params) p

/-- The table that was checked. -/
inductive TabledWith (p : DataPolicy) : Fams → Prop where
  | nil : TabledWith p {sig := {}}
  | push : TabledWith p D → DataOK D f need p → TabledWith p (D.push f need)

abbrev Tabled := TabledWith .standard
theorem Tabled.nil : Tabled {sig := {}} := TabledWith.nil

end Yuta.Admission
