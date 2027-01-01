import Yuta.Ownership_Binding_Dynamic

/-! Comparing differently bracketed cuts requires transporting a
dependent result, not only reassociating the underlying heap effects. -/
namespace Binding
variable {G : Type} {A : Ty G} {B : Ty (Ext G A)} {C : Ty (Ext (Ext G A) B)}

abbrev unpack (A : Ty G) (B : Ty (Ext G A)) (z : Ext G (SumT A B)) : Ext (Ext G A) B :=
  ⟨⟨z.1,z.2.1⟩,z.2.2⟩

abbrev rotate (A : Ty G) (B : Ty (Ext G A)) (C : Ty (Ext (Ext G A) B))
    (g : G) (v : SumT (SumT A B) (C ∘ unpack A B) g) :
    SumT A (SumT B C) g := ⟨v.1.1,v.1.2,v.2⟩

namespace Code
def left (a : Code G A) (b : Code (Ext G A) B) (c : Code (Ext (Ext G A) B) C) :
    Code G (SumT A (SumT B C)) :=
  .map (rotate A B C) (.bind (.bind a b) (sub (unpack A B) c))

def right (a : Code G A) (b : Code (Ext G A) B) (c : Code (Ext (Ext G A) B) C) :
    Code G (SumT A (SumT B C)) :=
  .bind a (.bind b c)

theorem reassociate (a : Code G A) (b : Code (Ext G A) B)
    (c : Code (Ext (Ext G A) B) C) (g : G) :
    (left a b c).plan g = (right a b c).plan g := by
  simp only [left,right,plan,natural,List.append_assoc]

/-- For any further typed substitution, success, residual stock and
all values agree, in particular when an intermediate step fails. -/
theorem associative {D : Type} (s : D → G) (d : D) (h : Heap)
    (a : Code G A) (b : Code (Ext G A) B) (c : Code (Ext (Ext G A) B) C) :
    eval (sub s (left a b c)) d h = eval (sub s (right a b c)) d h := by
  rw [run_sub,run_sub,execute,execute,reassociate]
end Code

namespace Dynamic
variable {H : Type}

/-- Executing three state-sensitive computations, retaining the
typed witnesses, is independent of bracketing too. -/
theorem associative (a : Run H G A) (b : Run H (Ext G A) B)
    (c : Run H (Ext (Ext G A) B) C) (g : G) (h : H) :
    (cut (A := SumT A B) (B := C ∘ unpack A B) id
        (cut (A := A) id a b) (fun z => c (unpack A B z)) g h).map
          (fun r => (rotate A B C g r.1,r.2)) =
    cut (A := A) (B := SumT B C) id a (cut (A := B) id b c) g h := by
  simp only [cut,id]
  cases a g h with
  | none => rfl
  | some r =>
    obtain ⟨x,j⟩ := r
    simp only [Option.bind_some]
    cases b ⟨g,x⟩ j with
    | none => rfl
    | some t =>
      obtain ⟨y,k⟩ := t
      simp only [Option.map_some,Option.bind_some,unpack]
      cases c ⟨⟨g,x⟩,y⟩ k <;> rfl
end Dynamic
end Binding
