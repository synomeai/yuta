import YutaLink.Component
open YutaCore YutaUsage ModuleBoundary
namespace KBFirst
def add (I : Interface) : Interface where
  n := I.n+1
  ctx := .bind I.ctx (.pass .linear) (.univ 0)
  formed := .bind I.formed ⟨1,_,.univ,_,.refl,.refl⟩
  valid := .bind I.valid (by trivial) (by intro h; cases h)
def one := add ModuleBoundary.empty
def two := add one
def route (a b : Fin 2) : Bool :=
  match certify 20 two two (fun i => .var (if i.val = 0 then a else b)) with
  | .ok _ => true
  | .error _ => false
#guard [route 0 0,route 0 1,route 1 0,route 1 1] == [false,true,true,false]
#guard (certify 20 one one (fun _ => .var (0 : Fin 1))).isOk
#guard !(certify 20 one two (fun _ => .var (0 : Fin 1))).isOk
theorem compose {I J K : Interface} (f : Component I J) (g : Component J K)
    {t A : Term K.n} {p : Plan K.n} (h : Accepted K.ctx t A p) :
    Accepted I.ctx (sub f.term (sub g.term t)) (sub f.term (sub g.term A))
      ((p.replace g.plan).replace f.plan) := f.fill (g.fill h)

-- Abstract coverage model. Nat identifies the implementation.
structure Base where
  Goal : Type
  required : Goal → Prop
  holds : Nat → Goal → Prop
def accepts (b : Base) (i : Nat) (submitted : b.Goal → Prop) :=
  (∀ g, b.required g → submitted g) ∧ (∀ g, submitted g → b.holds i g)
theorem covered (b : Base) (i : Nat) :
    (∃ s, accepts b i s) ↔ ∀ g, b.required g → b.holds i g := by
  constructor
  · rintro ⟨s,h,k⟩ g hg
    exact k g (h g hg)
  · intro h
    exact ⟨b.required,fun _ x => x,h⟩
theorem stale (b : Base) (i j : Nat) (s : b.Goal → Prop)
    (g : b.Goal) (r : b.required g) (old : accepts b i s) (bad : ¬ b.holds j g) :
    ¬ accepts b j s := fun h => bad (h.2 g (old.1 g r))
theorem reuse (b : Base) (i j : Nat) (s : b.Goal → Prop)
    (old : accepts b i s) (transfer : ∀ g, s g → b.holds i g → b.holds j g) :
    accepts b j s := ⟨old.1,fun g hg => transfer g hg (old.2 g hg)⟩
theorem pack (b : Base) :
    (∃ i s, accepts b i s) ↔ Nonempty {i // ∀ g, b.required g → b.holds i g} := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨⟨i,(covered b i).mp h⟩⟩
  · rintro ⟨⟨i,h⟩⟩
    exact ⟨i,(covered b i).mpr h⟩
theorem fresh (n : Nat) : ((n,n),n+1) ≠ ((n,n+1),n+2) := by simp
#print axioms compose
#print axioms covered
#print axioms stale
#print axioms reuse
#print axioms pack
#print axioms fresh
end KBFirst
