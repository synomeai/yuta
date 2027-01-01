import Yuta.Kernel_Relations
import Yuta.Kernel_Universality_Initial
import Yuta.Kernel_Binding_Derived

/-! Fold a dependent program into local operations, or fold its
specification backwards into predicates. The two implementations are
independent. Uniqueness proves the substitution and observation law. -/
namespace Universality
open Binding.Derived CompositionOrigin.Telescope

variable {N G D H X Y : Type} {J : Join H}

def chain (a : Op J X) (b : X → Op J Y) : Op J Y where
  run h := (a.run h).bind fun x => (b x.1).run x.2
  localize := by
    intro h y k f w e z
    obtain ⟨⟨x,j⟩,u,v⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨j',u',z'⟩ := a.localize _ _ _ _ _ u z
    obtain ⟨k',v',z''⟩ := (b x).localize _ _ _ _ _ v z'
    exact ⟨k',Option.bind_eq_some_iff.mpr ⟨(x,j'),u',v'⟩,z''⟩

theorem backwards (a : Op J X) (b : X → Op J Y) (Q : Y → H → Prop) (h : H) :
    wp (chain a b) Q h ↔ wp a (fun x => wp (b x) Q) h := by
  constructor
  · rintro ⟨y,k,e,q⟩
    obtain ⟨⟨x,j⟩,u,v⟩ := Option.bind_eq_some_iff.mp e
    exact ⟨x,j,u,y,k,v,q⟩
  · rintro ⟨x,j,u,y,k,v,q⟩
    exact ⟨y,k,Option.bind_eq_some_iff.mpr ⟨(x,j),u,v⟩,q⟩

structure Loop (C : Counter N) (J : Join H) (V : N → G → Type) where
  start : Prog J G (V C.zero)
  step : ∀ n, Prog J (Sigma (V n)) (V (C.next n) ∘ Sigma.fst)

namespace Loop
variable {C : Counter N} {V : N → G → Type} (p : Loop C J V) (I : C.Initial)

def pull (s : D → G) : Loop C J (fun n => V n ∘ s) where
  start := walk s p.start
  step n := walk (keep s (V n)) (p.step n)

abbrev Machine (J : Join H) (V : N → G → Type) (n : N) := ∀ g, Op J (V n g)
abbrev Policy (H : Type) (V : N → G → Type) (n : N) := ∀ g, (V n g → H → Prop) → H → Prop

def advance (n : N) (a : Machine J V n) : Machine J V (C.next n) :=
  fun g => chain (a g) (fun x => suspend (p.step n) ⟨g,x⟩)

def machine := C.eliminate I (Machine J V) (suspend p.start) p.advance

def demand (n : N) (r : Policy H V n) : Policy H V (C.next n) :=
  fun g Q => r g (fun x => wp (suspend (p.step n) ⟨g,x⟩) Q)

def rights := C.eliminate I (Policy H V) (fun g => wp (suspend p.start g)) p.demand

def run (n : N) : Prog J G (V n) := .ask ((p.machine I).val n)

/-- Reindexing commutes with the machine itself, before any observation. -/
theorem transport (s : D → G) (n : N) (d : D) :
    ((p.pull s).machine I).val n d = (p.machine I).val n (s d) := by
  have walkOp {D B : Type} {A : B → Type} (a : Prog J B A) (r : D → B) (x : D) :
      suspend (walk r a) x = suspend a (r x) := by
    unfold suspend
    congr 1
    exact funext (natural a r x)
  induction n using C.inductionOf (C.eliminate I) with
  | z =>
    rw [((p.pull s).machine I).property.1,(p.machine I).property.1]
    exact walkOp ..
  | s n ih =>
    rw [((p.pull s).machine I).property.2,(p.machine I).property.2]
    unfold advance
    rw [ih]
    congr 1
    funext x
    exact walkOp ..

/-- The operational and predicate folds obey the same recursion equations. -/
theorem coincide :
    (fun n g => wp ((p.machine I).val n g)) = (p.rights I).val := by
  refine C.rules_unique (C.eliminate I) ?_ (p.rights I).property
  constructor
  · funext g Q
    dsimp only
    rw [(p.machine I).property.1]
  · intro n
    funext g Q h
    dsimp only
    rw [(p.machine I).property.2]
    exact propext (backwards ..)

theorem fundamental (s : D → G) (n : N) (d : D) (h : H) (Q : V n (s d) → H → Prop) :
    Safe ((p.pull s).run I n) d h Q ↔ (p.rights I).val n (s d) Q h := by
  change wp (((p.pull s).machine I).val n d) Q h ↔ _
  rw [p.transport I, ← p.coincide I]

end Loop

open Yuta.Relational (entails entails_ext)

/-- The computed policy is the unique weakest precondition for the loop. -/
theorem Loop.permission {C : Counter N} {V : N → G → Type} (p : Loop C J V) (I : C.Initial)
    (s : D → G) (n : N) (d : D) (Q : V n (s d) → H → Prop) (W : H → Prop) :
    (∀ P, entails P (fun h => Safe ((p.pull s).run I n) d h Q) ↔ entails P W) ↔
      W = (p.rights I).val n (s d) Q := by
  simp only [entails_ext, p.fundamental I]

end Universality
