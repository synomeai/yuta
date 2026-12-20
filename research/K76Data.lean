import research.K75
import research.K75Family

namespace Research.K76.Data

-- A telescope is a sequence of fields where later field types may use
-- earlier values. No reference to the family under definition is allowed.
inductive Tel : Type 1 where
  | nil
  | field (mode : Yuta.Mixed.Mode) (A : Type) (rest : A → Tel)

def Args : Tel → Type
  | .nil => Unit
  | .field _ A B => Σ x : A, Args (B x)

structure Decl where
  Index : Type
  Tag : Type
  fields : Tag → Tel
  result : (c : Tag) → Args (fields c) → Index

inductive Val (D : Decl) : D.Index → Type where
  | make (c : D.Tag) (xs : Args (D.fields c)) : Val D (D.result c xs)

variable {D : Decl}
abbrev Motive (D : Decl) := (i : D.Index) → Val D i → Type
abbrev Branches (P : Motive D) :=
  (c : D.Tag) → (xs : Args (D.fields c)) → P (D.result c xs) (.make c xs)

def elim (P : Motive D) (k : Branches P) {i} (x : Val D i) : P i x := by
  cases x with | make c xs => exact k c xs

theorem beta (P : Motive D) (k : Branches P) (c : D.Tag) (xs : Args (D.fields c)) :
    elim P k (.make c xs) = k c xs := rfl

-- Substitution of ambient parameters commutes with elimination.
theorem naturality {G H : Type} (σ : H → G) (P : G → Motive D)
    (k : (g : G) → Branches (P g)) (i : G → D.Index) (x : (g : G) → Val D (i g)) (h : H) :
    (fun g => elim (P g) (k g) (x g)) (σ h) =
      elim (P (σ h)) (k (σ h)) (x (σ h)) := rfl

def pairD (A : Type) (B : A → Type) : Decl :=
  ⟨Unit,Unit,fun _ => .field .linear A (fun a => .field .erased (B a) (fun _ => .nil)),fun _ _ => ()⟩
def pack {A : Type} {B : A → Type} (s : Sigma B) : Val (pairD A B) () :=
  Val.make (D := pairD A B) () ⟨s.1,s.2,()⟩
def unpack {A : Type} {B : A → Type} (x : Val (pairD A B) ()) : Sigma B :=
  elim (D := pairD A B) (fun _ _ => Sigma B) (fun _ xs => ⟨xs.1,xs.2.1⟩) x
theorem pairBeta {A : Type} {B : A → Type} (s : Sigma B) : unpack (pack s) = s := rfl

def idD {A : Type} (x : A) : Decl := ⟨A,Unit,fun _ => .nil,fun _ _ => x⟩
def reflAt {A : Type} (x : A) : Val (idD x) x := Val.make (D := idD x) () ()
def J {A : Type} {x : A} (P : Motive (idD x)) (base : P x (reflAt x)) {y}
    (e : Val (idD x) y) : P y e := elim P (fun _ _ => base) e
theorem jBeta {A : Type} {x : A} (P : Motive (idD x)) (base : P x (reflAt x)) :
    J P base (reflAt x) = base := rfl

open K70.Rights
def closeD (k : Key) : Decl where
  Index := Bool
  Tag := Bool
  fields
    | true => .field .erased {t : Ticket // t = ⟨next k,.owner⟩} (fun _ => .nil)
    | false => .field .erased {t : Ticket // t = ⟨k,.left⟩} (fun _ =>
        .field .erased {t : Ticket // t = ⟨k,.right⟩} (fun _ => .nil))
  result c _ := c

-- Projection can erase the two proofs while retaining the constructor.
def tag {i} (x : Val D i) : D.Tag := elim (fun _ _ => D.Tag) (fun c _ => c) x
theorem closeTag (k : Key) (b : Bool) (xs : Args ((closeD k).fields b)) :
    tag (Val.make (D := closeD k) b xs) = b := rfl

-- Separate operational check with real K7 scans. Each branch returns the
-- same outer resource alongside its own evidence. Its slots differ by arity.
namespace Branch
open Yuta.K7 Yuta.Mixed K70.Borrow
def one := Ctx.bind (.bind .nil .linear key) .erased key
def two := Ctx.bind one .erased key
def ok : Term 2 := .pack (.sigma .linear .erased key key) (.var 1) (.var 0)
def refused : Term 3 := .pack (.sigma .linear .linear key (.sigma .erased .erased key key))
  (.var 2) (.pack (.sigma .erased .erased key key) (.var 1) (.var 0))
def bad : Term 3 := .pack (.sigma .linear .linear key (.sigma .erased .erased key key))
  (.var 2) (.pack (.sigma .erased .erased key key) (.var 0) (.var 0))
theorem sameOuter (x : Nat) :
    (compile 12 one ok).bind (run 8 [.atom x]) = some (.pair (some (.atom x)) none) ∧
    (compile 12 two refused).bind (run 8 [.atom x]) =
      some (.pair (some (.atom x)) (some (.pair none none))) := ⟨rfl,rfl⟩
end Branch
end Research.K76.Data

namespace Research.K76.Data.TypedFields
open Yuta.K7 Yuta.K7.Conv Yuta.Mixed

-- K7 syntax-level analogue of supplying an arbitrary finite telescope:
-- start with ambient images and instantiate one more dependent field.
variable {n m : Nat} {Γ : Ctx n} {Δ : Ctx m} {σ : Sub n m}
def extend (σ : Sub n m) (x : Term m) : Sub (n+1) m :=
  Fin.cases x σ

theorem supply (h : Conv.Maps Γ Δ σ) {A : Term n} {x : Term m}
    (u : Mode) (e : AtType Δ x (sub σ A)) :
    Conv.Maps (.bind Γ u A) Δ (extend σ x) := by
  have wkSub (t : Term n) : sub (extend σ x) (wk t) = sub σ t := by
    unfold wk
    rw [sub_ren]
    rfl
  intro i
  cases i using Fin.cases with
  | zero =>
    change AtType Δ x (sub (extend σ x) (wk A))
    rwa [wkSub]
  | succ j =>
    change AtType Δ (σ j) (sub (extend σ x) (wk (lookup Γ j)))
    rw [wkSub]
    exact h j

theorem body (h : Conv.Maps Γ Δ σ) {A : Term n} {x : Term m}
    (e : AtType Δ x (sub σ A)) {t B : Term (n+1)}
    (b : Typed (.bind Γ u A) t B) :
    AtType Δ (sub (extend σ x) t) (sub (extend σ x) B) := b.substitute (supply h _ e)

end Research.K76.Data.TypedFields

namespace Research.K76.Data.Branch
open Yuta.K7 Yuta.Mixed K6.Branch
-- Read the actual ambient demands under different arities; eliminate only
-- the branch-local binders after checking them with K7.
def ambient {n} (g : Ctx (n+1)) (t : Term (n+1)) : Option (Demand 1) := do
  let _ ← Yuta.K7.check 12 g t
  let (d,_) ← scan (fun x => reduce 12 x) g t
  return fun _ => d (Fin.last n)
def branches (f : Cost 1 → Cost 1 → Cost 1) (a : Term 3) : Bool :=
  match ambient one ok, ambient two a with
  | some u, some v => K6.Branch.check (fun _ => .linear) (f (.use u) (.use v))
  | _,_ => false
example : branches .alt refused = true := by decide
example : branches .seq refused = false := by decide
example : branches .alt bad = false := by decide
end Research.K76.Data.Branch
