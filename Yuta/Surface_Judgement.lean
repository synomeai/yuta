import Yuta.Surface_Values
import Yuta.Surface_Reader
import Yuta.Surface_Inputs

/-! A reading at the supplied inputs. Expressions in the judgement have
already had their globals instantiated. Local variables are named by the
source, and the kernel uses ordinary substitution for dependent types. -/
namespace Surface.Reread.Judgement
open Yuta.Term Yuta.Metatheory
open _root_.Yuta.Typing (Sig)
open Yuta.Admission.Moves (Ev El Shut Ty Vals fieldsAt)

abbrev Context := List (String × Expr × Expr)

structure Language where
  sig : Sig
  marks : Marks
  names : String → Expr → Expr → Prop

def TrueAt (Φ : Equations) := ∀ p ∈ Φ, Ev p.1 p.2

/-- A cover is a set of alternatives. There is no order on the set. -/
def Cover (Φ : Equations) (alternatives : Equations → Prop) :=
  TrueAt Φ → ∃ Ψ, alternatives Ψ ∧ TrueAt (Ψ ++ Φ)

inductive Equal (Φ : Equations) : Expr → Expr → Prop where
  | compute : Ev a b → Equal Φ a b
  | fact : (a,b) ∈ Φ → Equal Φ a b
  | symm : Equal Φ a b → Equal Φ b a
  | trans : Equal Φ a b → Equal Φ b c → Equal Φ a c
  | app : Equal Φ f g → Equal Φ x y → Equal Φ (.app f x) (.app g y)
  | inst : Equal Φ A B → Equal Φ x y → Equal Φ (Yuta.Term.subst [x] A) (Yuta.Term.subst [y] B)

def Member (D : Language) (Φ : Equations) (u a : Expr) :=
  TrueAt Φ → Shut u ∧ El D.sig.fams u a

/-- Extensionality is used at a result, never as a type conversion. -/
inductive Same (D : Language) (Φ : Equations) : Expr → Expr → Expr → Prop where
  | equal : Equal Φ t u → Same D Φ a t u
  | each : Equal Φ a (.pi k m X B) →
      (∀ u, Shut u → El D.sig.fams u X →
        Same D Φ (Yuta.Term.subst [u] B) (.app t u) (.app r u)) → Same D Φ a t r

def combine (a b : Option Context) : Option Context := do
  let xs ← a
  let ys ← b
  return ys ++ xs

/- The pattern and the constructor are compared by their source
names. The tag is justified independently by the signature. -/
mutual
inductive Pattern (D : Language) (Φ : Equations) : Pat → Expr → Expr → Option Context → Prop where
  | refl : D.marks.eq k → (∀ j c, ¬ D.marks.ctor k j c) →
      Pattern D Φ (.ctor p "refl" []) t (.fam k ix) (some [])
  | wild : Pattern D Φ (.wild p) t a (some [])
  | var : Pattern D Φ (.var p x) t a (some [(x,t,a)])
  | conv : Equal Φ t u → Equal Φ a b → Pattern D Φ p u b out → Pattern D Φ p t a out
  | pair : Member D Φ x X → Pattern D Φ l x X left → Pattern D Φ r y (Yuta.Term.subst [x] B) right →
      Pattern D Φ (.tuple p l r) (.pack S x y) (.sigma k m X B) (combine left right)
  | pairMiss : Pattern D Φ l x X none →
      Pattern D Φ (.tuple p l r) (.pack S x y) (.sigma k m X B) none
  | con : D.sig.find k = some g → g.shape.rows[j]? = some row →
      as.length = g.params → us.length = g.params → ¬ D.marks.eq k →
      (∀ d, D.marks.ctor k j d → d = name) →
      Patterns D Φ ps ys [] (fieldsAt g k as row) out →
      Pattern D Φ (.ctor p name ps) (.intro k j (us ++ ys)) (.fam k (as ++ ix)) out
  | miss : ¬ D.marks.eq k → (∀ d, D.marks.ctor k j d → d ≠ name) →
      Pattern D Φ (.ctor p name ps) (.intro k j xs) (.fam k ix) none
inductive Patterns (D : Language) (Φ : Equations) :
    List Pat → List Expr → List Expr → Ctx → Option Context → Prop where
  | nil : Patterns D Φ [] [] seen [] (some [])
  | cons : Pattern D Φ p x (Yuta.Term.subst seen b.ty) first →
      Patterns D Φ ps xs (x::seen) bs rest →
      Patterns D Φ (p::ps) (x::xs) seen (b::bs) (combine first rest)
  | missHead : Pattern D Φ p x (Yuta.Term.subst seen b.ty) none →
      Patterns D Φ (p::ps) (x::xs) seen (b::bs) none
end

inductive Arm (D : Language) (Φ : Equations) (t a : Expr) :
    List (Pat × Syn) → Context → Syn → Prop where
  | hit : Pattern D Φ p t a (some Δ) → Arm D Φ t a ((p,e)::alts) Δ e
  | skip : Pattern D Φ p t a none → Arm D Φ t a alts Δ e →
      Arm D Φ t a ((p,b)::alts) Δ e

inductive Equation (D : Language) : String → Context → Prop where
  | none : Equation D "" []
  | named : x ≠ "" → D.marks.eq k →
      Equation D x [(x,.intro k 0 (ix ++ [u]),.fam k (ix ++ [u,u]))]

inductive Ordinary (Γ : Context) (xs : List Syn) : Syn → Prop where
  | localName : local_ Γ x ts = some pair → Ordinary Γ xs (.name p x ts)
  | name : local_ Γ x ts = none → isUpper x = false → (x == "refl") = false →
      Ordinary Γ xs (.name p x ts)
  | other : (∀ p x ts, f ≠ .name p x ts) → Ordinary Γ xs f

inductive Constructor (Γ : Context) (x : String) : Syn → List Syn → Prop where
  | bare : local_ Γ x ts = none → isUpper x = true → (x == "refl") = false →
      Constructor Γ x (.name p x ts) []
  | call : local_ Γ x ts = none → isUpper x = true →
      Constructor Γ x (.call p (.name q x ts) xs) xs

/-- A closure is a captured environment and the residual source. -/
structure Closure where
  captured : Context
  params : List Surface.Param
  body : Syn

def Closure.resume (p : Pos) (f : Closure) :=
  if f.params.isEmpty then f.body else Syn.lam p f.params f.body

/-- A type argument can itself denote a closed arrow or product. -/
inductive Reference : Syn → Prop where
  | name : Reference (.name p x ts)
  | known : Reference (.known r)
  | arrow : Reference (.arrow p o ps e)
  | pair : Reference (.tuple p a e)

/-- A reference at the outermost level of a written type. A closed
type argument may be applied to an empty list of indices. -/
inductive Atom : Syn → Prop where
  | name : Atom (.name p x ts)
  | known : Atom (.known r)
  | applied : Reference r → Atom (.call p r [])

/-- An instance head is chosen independently of the direction of
elaboration. The prefix contains its already supplied parameters. -/
structure Instance (D : Language) (head : Syn) (k : String) (pre : List Expr)
    (bs : Ctx) : Prop where
  syntaxHead : Reference head
  forms : ∀ ys, Vals D.sig.fams pre.reverse bs ys → Ty D.sig.fams (.fam k (pre ++ ys))

structure EqualityFamily (D : Language) (k : String) (ix : List Expr) (A : Expr) : Prop where
  mark : D.marks.eq k
  forms : ∀ x y, El D.sig.fams x A → El D.sig.fams y A →
    Ty D.sig.fams (.fam k (ix ++ [x,y]))

mutual
inductive Reads (D : Language) : Equations → Context → Syn → Expr → Expr → Prop where
  | var : local_ Γ x ts = some (t,a) → Reads D Φ Γ (.name p x ts) t a
  | declared : local_ Γ x ts = none → D.names x t a → Reads D Φ Γ (.name p x ts) t a
  | refl : local_ Γ "refl" [] = none → D.marks.eq k →
      Reads D Φ Γ (.name p "refl" []) (.intro k 0 (ix ++ [x])) (.fam k (ix ++ [x,x]))
  | ctor : Constructor Γ name e xs → D.marks.ctor k j name → D.sig.find k = some g →
      g.shape.rows[j]? = some row → as.length = g.params → us.length = g.params →
      Fields D Φ Γ xs [] (fieldsAt g k as row) ys →
      Reads D Φ Γ e (.intro k j (us ++ ys)) (.fam k (as ++ ix))
  | call : Ordinary Γ xs f → Reads D Φ Γ f g A → Args D Φ Γ g A xs t a →
      Reads D Φ Γ (.call p f xs) t a
  | unitFn : Reads D Φ Γ b t a → Reads D Φ Γ (.lam p [] b) t a
  | fn : (∀ u, Shut u → El D.sig.fams u X →
      let next : Closure := ⟨(Surface.Param.name z,u,X)::Γ,zs,b⟩
      Reads D Φ next.captured (next.resume p) (.app t u) (Yuta.Term.subst [u] B)) →
      Reads D Φ Γ (.lam p (z::zs) b) t (.pi k m X B)
  | pair : a.ty = some l → Reads D Φ Γ l x X → Reads D Φ Γ r y (Yuta.Term.subst [x] B) →
      Reads D Φ Γ (.tuple p a r) (.pack S x y) (.sigma k m X B)
  | bind : Annotation D Φ Γ annot a → Reads D Φ Γ x u a →
      Pattern D Φ pat u a (some Δ) → Reads D Φ (Δ ++ Γ) b t A →
      Reads D Φ Γ (.bind p mode pat annot x b) t A
  | cases : Reads D Φ Γ x u a → Arm D Φ u a alts Δ b → Equation D eq eqVars →
      Reads D Φ (Δ ++ eqVars ++ Γ) b t A → Reads D Φ Γ (.cases p x eq alts) t A
  | rewrite : Reads D Φ Γ h pr (.fam k (ix ++ [x,y])) → D.marks.eq k →
      Reads D Φ Γ b t a → Reads D Φ Γ (.rewrite p back h b) t a
  | conv : Reads D Φ Γ e t a → Equal Φ a b → Reads D Φ Γ e t b
  | compare : Reads D Φ Γ e r a → Same D Φ a t r → Reads D Φ Γ e t a
  | split : Cover Φ branches → (∀ Ψ, branches Ψ → Reads D (Ψ ++ Φ) Γ e t a) →
      Reads D Φ Γ e t a
  | impossible : (TrueAt Φ → False) → Reads D Φ Γ e t a
inductive Args (D : Language) : Equations → Context → Expr → Expr → List Syn → Expr → Expr → Prop where
  | nil : Args D Φ Γ f a [] f a
  | cons : Equal Φ a (.pi k m X B) → Reads D Φ Γ e x X → Member D Φ x X →
      Args D Φ Γ (.app f x) (Yuta.Term.subst [x] B) es t b →
      Args D Φ Γ f a (e::es) t b
inductive Fields (D : Language) : Equations → Context → List Syn → List Expr → Ctx → List Expr → Prop where
  | noFields : Fields D Φ Γ [] seen [] []
  | field : Reads D Φ Γ e x (Yuta.Term.subst seen b.ty) → Fields D Φ Γ es (x::seen) bs xs →
      Fields D Φ Γ (e::es) seen (b::bs) (x::xs)
inductive Annotation (D : Language) : Equations → Context → Option Syn → Expr → Prop where
  | none : Annotation D Φ Γ none a
  /-- An erased annotation can also carry the actual successful type reading
  and a formation proof in the interpretation used by that reading. -/
  | checked {θ : SigMap} : Here D.sig D.marks L θ v c →
      Reread.type hs n t v c = .ok (a,d) → Ty D.sig.fams (θ.act a) →
      Annotation D Φ Γ (some t) (θ.act a)
  | written : Types D Φ Γ t a → Annotation D Φ Γ (some t) a
inductive Types (D : Language) : Equations → Context → Syn → Expr → Prop where
  | reference : Atom r → (TrueAt Φ → Ty D.sig.fams a) → Types D Φ Γ r a
  | family : Instance D r k pre bs → Indices D Φ Γ xs pre.reverse bs ys →
      Types D Φ Γ (.call p r xs) (.fam k (pre ++ ys))
  | same : EqualityFamily D k ix A → Reads D Φ Γ l x A → Member D Φ x A →
      Reads D Φ Γ r y A → Member D Φ y A → Types D Φ Γ (.same p l r) (.fam k (ix ++ [x,y]))
  | empty : Types D Φ Γ t b → Types D Φ Γ (.arrow p once [] t) b
  | arrow : z.ty = some l → Types D Φ Γ l X →
      (∀ u, Shut u → El D.sig.fams u X →
        Types D Φ ((z.name,u,X)::Γ) (.arrow p once zs r) (Yuta.Term.subst [u] B)) →
      Types D Φ Γ (.arrow p once (z::zs) r) (.pi k m X B)
  | product : z.ty = some l → Types D Φ Γ l X →
      (∀ u, Shut u → El D.sig.fams u X →
        Types D Φ ((z.name,u,X)::Γ) r (Yuta.Term.subst [u] B)) →
      Types D Φ Γ (.tuple p z r) (.sigma k m X B)
  | convert : Types D Φ Γ r a → Equal Φ a b → Types D Φ Γ r b
inductive Indices (D : Language) : Equations → Context → List Syn → List Expr → Ctx → List Expr → Prop where
  | noIndices : Indices D Φ Γ [] seen [] []
  | index : Reads D Φ Γ e x (Yuta.Term.subst seen b.ty) → Member D Φ x (Yuta.Term.subst seen b.ty) →
      Indices D Φ Γ es (x::seen) bs xs → Indices D Φ Γ (e::es) seen (b::bs) (x::xs)
end

section
variable {D : Language} {Φ : Equations} {a b t u : Expr}

theorem Equal.sound (h : Equal Φ a b) (ok : TrueAt Φ) : Ev a b := by
  induction h with
  | compute q => exact q
  | fact i => exact ok _ i
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | app _ _ i j => exact i.app j
  | inst _ _ i j => exact i.inst j

theorem Same.sound (h : Same D Φ a t u) (ok : TrueAt Φ) : Meets D.sig a t u := by
  induction h with
  | equal q => exact .same (q.sound ok)
  | each q _ ih => exact .each (q.sound ok) ih

end
end Surface.Reread.Judgement
