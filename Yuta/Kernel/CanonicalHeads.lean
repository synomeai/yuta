import Yuta.Kernel.Signature
import Yuta.Kernel.Inversion
import Yuta.Kernel.ScopedReduction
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

-- The form of a closed value, indexed by the term. The type is recorded
-- up to a common reduct, exactly as the kernel compares types.
inductive Value (d : Env) (T : Expr) : Expr → Prop where
  | univ : Join (.univ (l+1)) T → Value d T (.univ l)
  | pi : Join (.univ l) T → Value d T (.pi k m A B)
  | sigma : Join (.univ l) T → Value d T (.sigma m n A B)
  | fam : Join (.univ 0) T → Value d T (.fam key xs)
  | lam : Judges d [⟨m,A⟩] e B → Join (.pi k m A B) T → Value d T (.lam k m A e)
  | pack : Join S (.sigma m n A B) → Inst d [] [] [⟨m,A⟩,⟨n,B⟩] [x,y] → Join S T →
      Value d T (.pack S x y)
  | intro : family d key = .ok f → f.rows[j]? = some row →
      Inst d [] [] (row.fields.map (Field.binding key)) xs →
      Join (.fam key (row.result.map (Yuta.Term.subst xs.reverse))) T → Value d T (.intro key j xs)

theorem Value.convert (v : Value d t u) (p : Join t a) : Value d a u := by
  cases v with
  | univ h => exact .univ (h.trans p)
  | pi h => exact .pi (h.trans p)
  | sigma h => exact .sigma (h.trans p)
  | fam h => exact .fam (h.trans p)
  | lam j h => exact .lam j (h.trans p)
  | pack s i h => exact .pack s i (h.trans p)
  | intro f r i h => exact .intro f r i (h.trans p)

theorem Value.function {k m A B} (v : Value d (.pi k m A B) t) :
    ∃ C e, t = .lam k m C e ∧ Join C A ∧ ∃ D, Judges d [⟨m,C⟩] e D ∧ Join D B := by
  cases v with
  | lam j h => obtain ⟨rfl,rfl,p,q⟩ := h.pi; exact ⟨_,_,rfl,p,_,j,q⟩
  | pack s _ h => cases Join.head (s.symm.trans h) rfl rfl
  | _ => rename_i h; cases Join.head h rfl rfl

theorem Value.pair {m n A B} (v : Value d (.sigma m n A B) t) :
    ∃ S x y, t = .pack S x y ∧ Join S (.sigma m n A B) ∧
      ∃ C D, Join C A ∧ Join D B ∧ Inst d [] [] [⟨m,C⟩,⟨n,D⟩] [x,y] := by
  cases v with
  | pack s i h =>
    obtain ⟨rfl,rfl,p,q⟩ := (s.symm.trans h).sigma
    exact ⟨_,_,_,rfl,h,_,_,p,q,i⟩
  | _ => rename_i h; cases Join.head h rfl rfl

theorem Value.data {key ix} (v : Value d (.fam key ix) t) :
    ∃ f j row xs, t = .intro key j xs ∧ family d key = .ok f ∧ f.rows[j]? = some row ∧
      Inst d [] [] (row.fields.map (Field.binding key)) xs ∧
      Join (.fam key (row.result.map (Yuta.Term.subst xs.reverse))) (.fam key ix) := by
  cases v with
  | intro f r i h => cases Join.head h rfl rfl; exact ⟨_,_,_,_,rfl,f,r,i,h⟩
  | pack s _ h => cases Join.head (s.symm.trans h) rfl rfl
  | _ => rename_i h; cases Join.head h rfl rfl

theorem Value.type {l} (v : Value d (.univ l) t) :
    (∃ i, t = .univ i ∧ l = i+1) ∨ (∃ k m A B, t = .pi k m A B) ∨
      (∃ m n A B, t = .sigma m n A B) ∨ (∃ key xs, t = .fam key xs ∧ l = 0) := by
  cases v with
  | univ h => exact .inl ⟨_,rfl,h.levels.symm⟩
  | pi => exact .inr (.inl ⟨_,_,_,_,rfl⟩)
  | sigma => exact .inr (.inr (.inl ⟨_,_,_,_,rfl⟩))
  | fam h => exact .inr (.inr (.inr ⟨_,_,rfl,h.levels.symm⟩))
  | pack s _ h => cases Join.head (s.symm.trans h) rfl rfl
  | _ => rename_i h; cases Join.head h rfl rfl

theorem scopeWidth {key row bits m s} (h : branchScope key row bits m = .ok s) :
    bits.length = row.fields.length := by
  unfold branchScope at h
  rw [bindOK] at h
  obtain ⟨_,_,h⟩ := h
  simp only at h
  split at h
  · rename_i guard; simp at guard; exact guard.1.1
  · contradiction

-- The checked version. Definitions are expanded first, as in checkedNormal.
theorem Star.components {key xs} (p : Star (.fam key xs) t) :
    ∃ ys, t = .fam key ys ∧ ∀ i : Nat, ∀ x, xs[i]? = some x →
      ∃ y, ys[i]? = some y ∧ Star x y := by
  generalize e : Expr.fam key xs = z at p
  induction p generalizing xs with
  | refl => exact ⟨_,e.symm,fun _ _ h => ⟨_,h,.refl⟩⟩
  | cons h _ ih =>
    cases e
    cases h with
    | fam r =>
      obtain ⟨_,eq,k⟩ := ih rfl
      refine ⟨_,eq,fun i x h => ?_⟩
      obtain ⟨_,m,l⟩ := r.get h
      obtain ⟨_,n,q⟩ := k i _ m
      exact ⟨_,n,.cons l q⟩

theorem Join.components {key xs ys} (p : Join (.fam key xs) (.fam key ys)) (i : Nat) {x y}
    (l : xs[i]? = some x) (r : ys[i]? = some y) : Join x y := by
  obtain ⟨_,s,t⟩ := p
  obtain ⟨_,rfl,h⟩ := Star.components s
  obtain ⟨_,e,k⟩ := Star.components t
  cases e
  obtain ⟨_,m,q⟩ := h i _ l
  obtain ⟨_,n,w⟩ := k i _ r
  cases m.symm.trans n
  exact ⟨_,q,w⟩

end Canonical
end Yuta.Metatheory
