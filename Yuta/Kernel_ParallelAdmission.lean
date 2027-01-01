import Yuta.Kernel_ResourcePartition
import Yuta.Kernel_SharedRequirements
import Yuta.Kernel_DeclarationMorphismLaws

/-! UK-H15: when can fillings made apart be put together? The checker decides
afterwards who owns each single-use value: some division `c` must suit all
holes. For a fixed division the accepted fillings are a product (`Cut` of
M1-K7); the choice of `c` is the only thing that couples the holes. -/
namespace Yuta.Decision.Parallel
open Partition Yuta.Term Yuta.Metatheory YutaUsage
variable {C I V : Type} (base : C → Prop) (fits : C → I → V → Prop)

/-- `p i` may be a filler or a hole left open. -/
def Under (c : C) (p : I → V) := ∀ i, fits c i (p i)
def Accepts (p : I → V) := ∃ c, base c ∧ Under fits c p

/-- Divide first, and any two pieces of work can be combined. -/
theorem allocated (c : C) (s : I → Bool) : Cut (Under fits c) s := by
  intro x y a b i
  unfold mix
  split
  · exact a i
  · exact b i

/-- Without that, exactly one common division has to exist for both sides. -/
theorem merge (s : I → Bool) (x y : I → V) : Accepts base fits (mix s x y) ↔
    ∃ c, base c ∧ (∀ i, s i = true → fits c i (x i)) ∧ ∀ i, s i = false → fits c i (y i) := by
  constructor
  · rintro ⟨c,b,h⟩
    exact ⟨c,b,fun i e => by simpa [mix,e] using h i,fun i e => by simpa [mix,e] using h i⟩
  · rintro ⟨c,b,h,k⟩
    refine ⟨c,b,fun i => ?_⟩
    cases e : s i with
    | true => simpa [mix,e] using h i e
    | false => simpa [mix,e] using k i e

/-- A reservation narrows the divisions that remain. Work that respects the
reservation of the other side can be combined with it. -/
theorem reserved (c : C) (b : base c) (s : I → Bool) {x y : I → V}
    (hx : Under fits c x) (hy : Under fits c y) : Accepts base fits (mix s x y) :=
  ⟨c,b,allocated fits c s x y hx hy⟩

/-- Three values, three holes. The first two fillers take `a` and `b`, the
third takes nothing. A division gives each value to one hole. -/
def takes (o : Fin 3 → Fin 3) (i : Fin 3) (filled : Bool) : Bool :=
  !filled || (match i with
    | 0 => o 0 == 0 && o 1 != 0 && o 2 != 0
    | 1 => o 1 == 1 && o 0 != 1 && o 2 != 1
    | 2 => o 0 != 2 && o 1 != 2 && o 2 != 2)

def owner (a b c : Fin 3) (v : Fin 3) : Fin 3 := match v with | 0 => a | 1 => b | 2 => c

def possible (x y z : Bool) : Bool :=
  (List.finRange 3).any fun a => (List.finRange 3).any fun b => (List.finRange 3).any fun c =>
    takes (owner a b c) 0 x && takes (owner a b c) 1 y && takes (owner a b c) 2 z

/-- Comparing the work two by two is not enough. -/
theorem pairsFit : possible true true false && possible true false true &&
    possible false true true && !possible true true true = true := by decide

/-- One single-use value, `u` in the program and `v`, `w` in two fillers. Both
fillings are accepted alone. Together they are accepted only if neither of
them touches the value. -/
theorem touched {u v w : D} (l : Fits lin (u+v)) (r : Fits lin (u+w)) :
    Fits lin (u+v+w) ↔ v = 0 ∧ w = 0 := by
  have ne : (1 : D) ≠ 0 := fun h => absurd (congrArg (fun x : D => x.get 0) h) (by decide)
  rw [Sharing.simultaneous] at l r
  rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases r with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => by decide⟩
  · exact absurd a ne
  · exact absurd a.symm ne
  · exact ⟨fun h => absurd h (by decide),fun h => absurd h.1 ne⟩

#print axioms allocated
#print axioms merge
#print axioms pairsFit
#print axioms touched
end Yuta.Decision.Parallel
