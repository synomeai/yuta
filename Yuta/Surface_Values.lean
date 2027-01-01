import Yuta.Surface_Image
import Yuta.Kernel_Placed

open Yuta (Paired)

/-! Kernel equalities and constructor marks used by the reader. -/
namespace Yuta.Admission.Moves
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory
open Many (erase eraseSub)

/-! ### Equal types have equal parts -/

theorem Ev.ofJoin {t u} (h : Join t u) : Ev t u := Even.of (Many.eraseJoin h)
theorem Ev.app {t u x y} (h : Ev t u) (k : Ev x y) : Ev (.app t x) (.app u y) := by
  simp only [Ev,erase] at *; exact h.app k
theorem Ev.inst {a b x y} (h : Ev a b) (k : Ev x y) : Ev (Yuta.Term.subst [x] a) (Yuta.Term.subst [y] b) := by
  simp only [Ev,eraseSub]; exact Even.inst h (.cons k .nil)
theorem Ev.beta {k m a t x} : Ev (.app (.lam k m a t) x) (Yuta.Term.subst [x] t) := by
  simp only [Ev,erase,eraseSub]; exact ⟨_,.par (.beta (.same _) (.same _)) .refl,.refl⟩
theorem Ev.ofPi {k b k' b' a a' t t'} (h : Ev (.pi k b a t) (.pi k' b' a' t')) : Ev a a' ∧ Ev t t' := by
  simp only [Ev,erase] at *; exact h.pi
theorem Ev.ofSigma {k b k' b' a a' t t'} (h : Ev (.sigma k b a t) (.sigma k' b' a' t')) : Ev a a' ∧ Ev t t' := by
  simp only [Ev,erase] at *; exact h.sigma
theorem Ev.ofFam {k l xs ys} (h : Ev (.fam k xs) (.fam l ys)) : k = l ∧ Paired Ev xs ys := by
  simp only [Ev,erase] at h; exact h.ofFam.imp_right ((Paired.map_iff (F := Even) (f := erase)).mp)
theorem Ev.ofIntro {k l i j xs ys} (h : Ev (.intro k i xs) (.intro l j ys)) : k = l ∧ i = j ∧ Paired Ev xs ys := by
  simp only [Ev,erase] at h
  obtain ⟨a,b,c⟩ := h.ofIntro
  exact ⟨a,b,(Paired.map_iff (F := Even) (f := erase)).mp c⟩
theorem Ev.ofPack {S x y S' x' y'} (h : Ev (.pack S x y) (.pack S' x' y')) : Ev x x' ∧ Ev y y' := by
  simp only [Ev,erase] at h
  obtain ⟨_,l,r⟩ := h
  obtain ⟨_,_,_,rfl,a,b⟩ := l.pack
  obtain ⟨_,_,_,e,c,d⟩ := r.pack
  cases e; exact ⟨a.trans c.symm,b.trans d.symm⟩
/-- Types of different forms are not equal. -/
theorem Ev.piFam {k b a t l xs} (h : Ev (.pi k b a t) (.fam l xs)) : False := by
  simp only [Ev,erase] at h; cases h.head (h := (1,"")) (h' := (3,l)) rfl rfl
theorem Ev.piSigma {k b a t k' b' a' t'} (h : Ev (.pi k b a t) (.sigma k' b' a' t')) : False := by
  simp only [Ev,erase] at h; cases h.head (h := (1,"")) (h' := (2,"")) rfl rfl
theorem Ev.sigmaFam {k b a t l xs} (h : Ev (.sigma k b a t) (.fam l xs)) : False := by
  simp only [Ev,erase] at h; cases h.head (h := (2,"")) (h' := (3,l)) rfl rfl

end Yuta.Admission.Moves

namespace Surface.Reread
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory
open _root_.Yuta.Typing (Sig Declared Decl)
open Yuta.Admission.Many (erase eraseSub)
open Yuta.Admission.Moves (Even El Ty Vals Shut Ev First indicesAt fieldsAt resultAt raisesPlug)

/-- What the kernel's names stand for in the source. -/
structure Marks where
  /-- The constructor of a family with a given number. -/
  ctor : String → Nat → String → Prop
  /-- The families that are equations. -/
  eq : String → Prop

/-! ### Proofs -/

/-- A type whose values are proofs of equations and nothing else. -/
inductive Proofs (s : Sig) (M : Marks) : Expr → Prop
  | eq : Ev A (.fam k ix) → M.eq k → Proofs s M A
  | pi : Ev A (.pi k m X B) → (∀ u, Shut u → El s.fams u X → Proofs s M (Yuta.Term.subst [u] B)) → Proofs s M A
  | sigma : Ev A (.sigma k m X B) → Proofs s M X → (∀ u, Shut u → El s.fams u X → Proofs s M (Yuta.Term.subst [u] B)) → Proofs s M A

section
variable {s : Sig} {M : Marks} {A B X t u x y : Expr}
theorem Proofs.conv (h : Proofs s M A) (e : Ev B A) : Proofs s M B := by
  cases h with
  | eq a b => exact .eq (e.trans a) b
  | pi a b => exact .pi (e.trans a) b
  | sigma a b c => exact .sigma (e.trans a) b c
theorem Proofs.ofPi {k m} (h : Proofs s M (.pi k m X B)) (sh : Shut u) (j : El s.fams u X) : Proofs s M (Yuta.Term.subst [u] B) := by
  cases h with
  | eq a => exact a.piFam.elim
  | sigma a => exact a.piSigma.elim
  | pi a b => obtain ⟨p,q⟩ := a.ofPi; exact (b u sh (j.conv p)).conv (q.inst (.refl _))
theorem Proofs.ofSigma {k m} (h : Proofs s M (.sigma k m X B)) : Proofs s M X ∧ ∀ u, Shut u → El s.fams u X → Proofs s M (Yuta.Term.subst [u] B) := by
  cases h with
  | eq a => exact a.sigmaFam.elim
  | pi a => exact a.symm.piSigma.elim
  | sigma a b c => obtain ⟨p,q⟩ := a.ofSigma; exact ⟨b.conv p,fun u sh j => (c u sh (j.conv p)).conv (q.inst (.refl _))⟩
theorem Proofs.ofFam {k ix} (h : Proofs s M (.fam k ix)) : M.eq k := by
  cases h with
  | pi a => exact a.symm.piFam.elim
  | sigma a => exact a.symm.sigmaFam.elim
  | eq a b => obtain ⟨rfl,_⟩ := a.ofFam; exact b

end

/-- Equal members of `A`, functions at every closed argument. -/
inductive Meets (s : Sig) : Expr → Expr → Expr → Prop where
  | same : Ev l r → Meets s A l r
  | each : Ev A (.pi k m X B) → (∀ u, Shut u → El s.fams u X → Meets s (Yuta.Term.subst [u] B) (.app l u) (.app r u)) → Meets s A l r

end Surface.Reread
