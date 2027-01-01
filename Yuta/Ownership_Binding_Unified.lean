import Yuta.Ownership_Binding_Associativity
import Yuta.Ownership_Binding_Clients
import Yuta.Ownership_Binding_Boundary
import Yuta.Ownership_Binding_Vectors
import Yuta.Ownership_Binding_Reading

/-! Three readings of one dependent cut. Explicit postconditions,
an intermediate contract, and an exact address-wise requirement. -/
namespace Binding
open Binding.Dynamic
variable {G D : Type} {A : Ty G} {B : Ty (Ext G A)}

def Calculated (s : D → G) (u : Code D (A ∘ s)) (b : Code (Ext G A) B)
    (P : D → Heap → Prop) (Q : ∀ d, SumT A B (s d) → Heap → Prop) :=
  ∀ d h, P d h →
    let x := (u.plan d).value
    let y := (b.plan ⟨s d,x⟩).value
    let w := seq (u.account d) (b.account ⟨s d,x⟩)
    Enough w h ∧ Q d ⟨x,y⟩ (rest w h)

/-- The static side mentions neither execution of the linked program
nor any guessed intermediate state. It is exact in this fragment. -/
theorem fundamental (s : D → G) (u : Code D (A ∘ s)) (b : Code (Ext G A) B)
    (P : D → Heap → Prop) (Q : ∀ d, SumT A B (s d) → Heap → Prop) :
    let verified := Framed additive P (Code.cut s u b).eval Q
    let independent := Split s u.eval b.eval P Q
    let calculated := Calculated s u b P Q
    (verified ↔ independent) ∧ (independent ↔ calculated) := by
  refine ⟨codeFundamental ..,?_⟩
  rw [← codeFundamental]
  constructor
  · intro safe d h p
    obtain ⟨v,k,e,q,_⟩ := safe d h p
    rw [Code.exactRun,Code.charges,Code.planCut,pays_iff] at e
    obtain ⟨rfl,a,rfl⟩ := e
    exact ⟨a,q⟩
  · intro c d h p
    obtain ⟨a,q⟩ := c d h p
    have e : (Code.cut s u b).eval d h =
        some (⟨(u.plan d).value,(b.plan (Code.extend (A := A) s u d)).value⟩,
          rest (Code.total s u b d) h) :=
      (Code.exactRun ..).mpr (by rw [Code.charges,Code.planCut]; exact ⟨rfl,pays_iff.mpr ⟨a,rfl⟩⟩)
    exact ⟨_,_,e,q,fun _ _ => codeLocal _ _ _ _ _ _ _ e⟩

/-- Weakest sufficient precondition for a dependent result test.
Minimal requirements correspond to the largest permitted input set. -/
def weakest (s : D → G) (u : Code D (A ∘ s)) (b : Code (Ext G A) B)
    (Q : ∀ d, SumT A B (s d) → Heap → Prop) (d : D) (h : Heap) :=
  Enough (Code.total s u b d) h ∧
    Q d ⟨(u.plan d).value,(b.plan (Code.extend (A := A) s u d)).value⟩
      (rest (Code.total s u b d) h)

theorem weakest_iff (s : D → G) (u : Code D (A ∘ s)) (b : Code (Ext G A) B)
    (P : D → Heap → Prop) (Q : ∀ d, SumT A B (s d) → Heap → Prop) :
    Framed additive P (Code.cut s u b).eval Q ↔
    ∀ d h, P d h → weakest s u b Q d h :=
  let e := fundamental s u b P Q
  e.1.trans e.2

end Binding
