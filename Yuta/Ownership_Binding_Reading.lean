import Yuta.Ownership_Binding_Dynamic

/-! Reading data from a private cell changes the type of the second
computation. The auxiliary stock can be framed independently. -/
namespace Binding.Reading
open Binding.Dynamic
abbrev State := Option Nat × Nat
def join : Join State := fun h f w =>
  ((f.1 = none ∧ w.1 = h.1) ∨ (h.1 = none ∧ w.1 = f.1)) ∧ w.2 = h.2 + f.2

abbrev Index (_ : Unit) := Nat
abbrev Output (z : Ext Unit Index) := Vector Bool z.2

def read : Run State Unit Index :=
  fun _ h => h.1.map (fun n => (n,h))

def consume : Run State (Ext Unit Index) Output := fun z h =>
  if h.1 = some z.2 then some (Vector.replicate z.2 true,(none,h.2)) else none

theorem readLocal : Local join read := by
  intro g h v k f w e d
  simp only [read,Option.map_eq_some_iff,Prod.mk.injEq] at e
  obtain ⟨n,a,rfl,rfl⟩ := e
  have b : w.1 = some n := by have := d.1; grind
  exact ⟨w,by simp [read,b],d⟩

theorem consumeLocal : Local join consume := by
  intro g h v k f w e d
  unfold consume at e
  split at e
  · rename_i a
    cases e
    have b : w.1 = some g.2 := by have := d.1; grind
    have l : f.1 = none := by have := d.1; grind
    exact ⟨(none,w.2),by simp [consume,b],.inl ⟨l,rfl⟩,d.2⟩
  · contradiction

def pre (_ : Unit) (h : State) := h.1 ≠ none
def post (_ : Unit) (y : SumT Index Output ()) (k : State) :=
  k.1 = none ∧ y.2 = Vector.replicate y.1 true

def linked (_ : Unit) (x : Nat) (h : State) := h.1 = some x

theorem first : Valid pre read linked := by
  intro g h a
  cases e : h.1 with
  | none => exact False.elim (a e)
  | some n => exact ⟨n,h,by simp [read,e],e⟩

theorem second (g : Unit) (x : Nat) (k : State) (d : linked g x k) :
    Code.observes (consume ⟨g,x⟩ k) (fun y => post g ⟨x,y⟩) :=
  ⟨Vector.replicate x true,(none,k.2),by simp [consume,show k.1 = some x from d],rfl,rfl⟩

theorem readCut : Framed join pre (cut (A := Index) id read consume) post :=
  (fundamental (A := Index) id read consume readLocal consumeLocal pre post).mpr ⟨linked,first,second⟩

/-- Stronger than necessity of some dependency. The only intermediate
assertion that works for every input is this graph. -/
theorem uniqueMiddle (M : Unit → Nat → State → Prop)
    (u : Valid pre read M)
    (b : ∀ g x j, M g x j → Code.observes (consume ⟨g,x⟩ j) (fun y => post g ⟨x,y⟩)) :
    M = linked := by
  funext g x j
  apply propext
  constructor
  · intro d
    obtain ⟨_,_,e,_⟩ := b g x j d
    unfold consume at e
    split at e
    · assumption
    · contradiction
  · intro a
    change j.1 = some x at a
    obtain ⟨v,k,e,q⟩ := u g j (by simp [pre,a])
    simp only [read,a,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact q

/-- Classification by any tag preserving a valid cut must distinguish
every length. This is an injectivity lower bound, not a bit estimate. -/
theorem necessary {T : Type} (tag : Nat → T) (m : T → State → Prop)
    (a : Valid pre read (fun _ x => m (tag x)))
    (b : ∀ g x j, m (tag x) j → Code.observes (consume ⟨g,x⟩ j) (fun y => post g ⟨x,y⟩)) :
    Function.Injective tag := by
  have e := uniqueMiddle _ a b
  intro x y d
  have eq (n : Nat) : m (tag n) (some x,0) = (some x = some n) :=
    congrFun (congrFun (congrFun e ()) n) (some x,0)
  apply Option.some.inj
  rw [← eq y,← d,eq x]

/-- Observing the exact balance is incompatible with additive frames. -/
theorem notAdditive :
    ¬ Local additive (A := Index) (fun _ h => some (h 0,h)) := by
  intro l
  let z : Heap := fun _ => 0
  let f : Heap := fun _ => 1
  obtain ⟨_,e,_⟩ := l () z 0 z f (add z f) rfl rfl
  exact Nat.one_ne_zero (congrArg Prod.fst (Option.some.inj e))
end Binding.Reading
