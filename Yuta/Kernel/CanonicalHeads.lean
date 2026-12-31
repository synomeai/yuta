import Yuta.Kernel.Signature
import Yuta.Kernel.Inversion
import Yuta.Kernel.NormalForm
import Yuta.Kernel.Payload
import Yuta.Kernel.Principal

namespace Yuta.Metatheory
open Yuta.Term
namespace Canonical
variable {d : Env} {g : Ctx} {t a u : Expr}

-- Conversion can never identify two different type formers.
def head : Expr → Option (Nat × String)
  | .univ _ => some (0,"")
  | .pi .. => some (1,"")
  | .sigma .. => some (2,"")
  | .fam key _ => some (3,key)
  | _ => none

theorem Par.head {h} (p : Par t u) (e : head t = some h) : head u = some h := by
  cases p <;> simp_all [Canonical.head]

theorem Star.head {h} (p : Star t u) (e : head t = some h) : head u = some h := by
  induction p with
  | refl => exact e
  | cons l _ ih => exact ih (Par.head l e)

theorem Join.head {h k} (p : Join t u) (e : head t = some h) (f : head u = some k) : h = k := by
  obtain ⟨_,l,r⟩ := p
  exact Option.some.inj ((Star.head l e).symm.trans (Star.head r f))

end Canonical
end Yuta.Metatheory

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory
open Canonical (Join.head)

-- The form of a closed value, indexed by the term. The type is recorded
-- up to a common reduct, exactly as the kernel compares types.
inductive ValueWith (R : Resolution) (d : Sig) (T : Expr) : Expr → Prop where
  | univ : Join (.univ (l+1)) T → ValueWith R d T (.univ l)
  | pi : Join (.univ l) T → ValueWith R d T (.pi k m A B)
  | sigma : Join (.univ l) T → ValueWith R d T (.sigma m n A B)
  | fam : Join (.univ 0) T → ValueWith R d T (.fam key xs)
  | lam : TypesWith R d [⟨m,A⟩] e B → Join (.pi k m A B) T → ValueWith R d T (.lam k m A e)
  | pack : Join S (.sigma m n A B) → InstsWith R d [] [] [⟨m,A⟩,⟨n,B⟩] [x,y] → Join S T →
      ValueWith R d T (.pack S x y)
  | intro : d.find key = some f → f.shape.rows[j]? = some row →
      InstsWith R d [] [] (row.fields.map (Field.binding key)) xs →
      Join (.fam key (row.result.map (Yuta.Term.subst xs.reverse))) T → ValueWith R d T (.intro key j xs)

variable {R : Resolution} {d : Sig} {t a u : Expr}

theorem ValueWith.convert (v : ValueWith R d t u) (p : Join t a) : ValueWith R d a u := by
  cases v with
  | univ h => exact .univ (h.trans p)
  | pi h => exact .pi (h.trans p)
  | sigma h => exact .sigma (h.trans p)
  | fam h => exact .fam (h.trans p)
  | lam j h => exact .lam j (h.trans p)
  | pack s i h => exact .pack s i (h.trans p)
  | intro f r i h => exact .intro f r i (h.trans p)

theorem ValueWith.function {k m A B} (v : ValueWith R d (.pi k m A B) t) :
    ∃ C e, t = .lam k m C e ∧ Join C A ∧ ∃ D, TypesWith R d [⟨m,C⟩] e D ∧ Join D B := by
  cases v with
  | lam j h => obtain ⟨rfl,rfl,p,q⟩ := h.pi; exact ⟨_,_,rfl,p,_,j,q⟩
  | pack s _ h => cases Join.head (s.symm.trans h) rfl rfl
  | _ => rename_i h; cases Join.head h rfl rfl

theorem ValueWith.pair {m n A B} (v : ValueWith R d (.sigma m n A B) t) :
    ∃ S x y, t = .pack S x y ∧ Join S (.sigma m n A B) ∧
      ∃ C D, Join C A ∧ Join D B ∧ InstsWith R d [] [] [⟨m,C⟩,⟨n,D⟩] [x,y] := by
  cases v with
  | pack s i h =>
    obtain ⟨rfl,rfl,p,q⟩ := (s.symm.trans h).sigma
    exact ⟨_,_,_,rfl,h,_,_,p,q,i⟩
  | _ => rename_i h; cases Join.head h rfl rfl

theorem ValueWith.data {key ix} (v : ValueWith R d (.fam key ix) t) :
    ∃ f j row xs, t = .intro key j xs ∧ d.find key = some f ∧ f.shape.rows[j]? = some row ∧
      InstsWith R d [] [] (row.fields.map (Field.binding key)) xs ∧
      Join (.fam key (row.result.map (Yuta.Term.subst xs.reverse))) (.fam key ix) := by
  cases v with
  | intro f r i h => cases Join.head h rfl rfl; exact ⟨_,_,_,_,rfl,f,r,i,h⟩
  | pack s _ h => cases Join.head (s.symm.trans h) rfl rfl
  | _ => rename_i h; cases Join.head h rfl rfl

theorem ValueWith.type {l} (v : ValueWith R d (.univ l) t) :
    (∃ i, t = .univ i ∧ l = i+1) ∨ (∃ k m A B, t = .pi k m A B) ∨
      (∃ m n A B, t = .sigma m n A B) ∨ (∃ key xs, t = .fam key xs ∧ l = 0) := by
  cases v with
  | univ h => exact .inl ⟨_,rfl,h.levels.symm⟩
  | pi => exact .inr (.inl ⟨_,_,_,_,rfl⟩)
  | sigma => exact .inr (.inr (.inl ⟨_,_,_,_,rfl⟩))
  | fam h => exact .inr (.inr (.inr ⟨_,_,rfl,h.levels.symm⟩))
  | pack s _ h => cases Join.head (s.symm.trans h) rfl rfl
  | _ => rename_i h; cases Join.head h rfl rfl

abbrev Value := ValueWith Selected

end Yuta.Typing

namespace Yuta.Metatheory.Canonical
open Yuta.Term
variable {d : Env} {t : Expr}

abbrev Value (d : Env) := Yuta.Typing.ValueWith Yuta.Typing.Listed (Yuta.Typing.Ordered.asSig d)

theorem Value.sourceData {key ix} (v : Value d (.fam key ix) t) :
    ∃ f j row xs, t = .intro key j xs ∧ family d key = .ok f ∧ f.rows[j]? = some row ∧
      Inst d [] [] (row.fields.map (Field.binding key)) xs ∧
      Join (.fam key (row.result.map (Yuta.Term.subst xs.reverse))) (.fam key ix) := by
  obtain ⟨_,_,_,_,eq,h,r,i,p⟩ := v.data
  obtain ⟨_,f,rfl⟩ := Yuta.Typing.Ordered.sourceFamily h
  exact ⟨_,_,_,_,eq,f,r,i,p⟩

theorem Join.components {key xs ys} (p : Join (.fam key xs) (.fam key ys)) (i : Nat) {x y}
    (l : xs[i]? = some x) (r : ys[i]? = some y) : Join x y := by
  obtain ⟨_,s,t⟩ := p
  obtain ⟨_,rfl,h⟩ := s.famIndices
  obtain ⟨_,e,k⟩ := t.famIndices
  cases e
  obtain ⟨_,m,q⟩ := h.get l
  obtain ⟨_,n,w⟩ := k.get r
  cases m.symm.trans n
  exact ⟨_,q,w⟩

end Yuta.Metatheory.Canonical
