import research.Universality.Initial
import research.Binding.Derived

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

def wp (a : Op J X) (Q : X → H → Prop) (h : H) :=
  ∃ x k, a.run h = some (x,k) ∧ Q x k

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

theorem wp_walk {A : G → Type} (a : Prog J G A) (s : D → G) (d : D) (Q : A (s d) → H → Prop) :
    wp (suspend (walk s a) d) Q = wp (suspend a (s d)) Q := by
  funext h
  simp only [wp,suspend,natural]
  rfl

/-- Reindex before execution or after calculating the precondition.
Both sides satisfy the very same dependent recursion equations. -/
theorem coincide (s : D → G) :
    (fun n d => wp (((p.pull s).machine I).val n d)) =
    (fun n d => (p.rights I).val n (s d)) := by
  let r := (p.pull s).rights I
  apply Eq.trans (b := r.val)
  · apply r.unique
    constructor
    · funext d Q
      dsimp only
      rw [((p.pull s).machine I).law.1]
    · intro n
      funext d Q h
      dsimp only
      rw [((p.pull s).machine I).law.2]
      exact propext (backwards ..)
  · symm
    apply r.unique
    constructor
    · funext d Q
      dsimp only
      rw [(p.rights I).law.1]
      exact (wp_walk ..).symm
    · intro n
      funext d Q
      dsimp only
      rw [(p.rights I).law.2]
      unfold demand pull
      simp only [wp_walk]
      rfl

theorem fundamental (t : Tel G) (c : Col D t) (n : N) (d : D) (h : H)
    (Q : V n (read t c d) → H → Prop) :
    Safe ((p.pull (read t c)).run I n) d h Q ↔ (p.rights I).val n (read t c d) Q h := by
  let a := ((p.pull (read t c)).machine I).val n d
  have eq : wp a Q h = (p.rights I).val n (read t c d) Q h :=
    congrFun (congrFun (congrFun (congrFun (p.coincide I (read t c)) n) d) Q) h
  rw [← eq]
  constructor
  · exact fun ⟨x,k,e,q,_⟩ => ⟨x,k,e,q⟩
  · exact fun ⟨x,k,e,q⟩ => ⟨x,k,e,q,fun f w => a.localize h x k f w e⟩

end Loop
end Universality
