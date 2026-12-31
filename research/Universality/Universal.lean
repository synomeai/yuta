import research.Universality.Loop
import research.CompositionOrigin.Comprehension

namespace Universality
open Binding.Derived CompositionOrigin.Telescope
variable {G D N H : Type} {J : Join H}

def substitution (t : Tel G) (s : D → G) : Universal (fun c : Col D t => read t c = s) :=
  ⟨(tabulate t s).val,(tabulate t s).property,
    fun _ e => unique t _ _ (e.trans (tabulate t s).property.symm)⟩

def binder (t : Tel G) (c : Col D t) (A : G → Type) :
    Universal (fun q : Col (Sigma (A ∘ read t c)) (t.snoc A) =>
      ∀ z, (read (t.snoc A) q z).1 = read t c z.1 ∧ HEq (read (t.snoc A) q z).2 z.2) :=
  ⟨extend t c A,(square ..).mp rfl,fun _ e => (square ..).mpr e⟩

/-- Universal among sufficient preconditions under inclusion. No
linear order, cancellation or finite resource assumption is required. -/
def Weakest (ok : H → Prop) (W : H → Prop) :=
  ∀ P : H → Prop, (∀ h, P h → ok h) ↔ ∀ h, P h → W h

theorem weakestIff (ok W : H → Prop) : Weakest ok W ↔ W = ok := by
  constructor
  · intro e
    funext h
    exact propext ⟨(e W).mpr (fun _ x => x) h,(e ok).mp (fun _ x => x) h⟩
  · rintro rfl _
    rfl

variable {C : Counter N} {V : N → G → Type} (p : Loop C J V) (I : C.Initial)

def permission (t : Tel G) (c : Col D t) (n : N) (d : D)
    (Q : V n (read t c d) → H → Prop) :
    Universal (Weakest (fun h => Safe ((p.pull (read t c)).run I n) d h Q)) := by
  have e : (p.rights I).val n (read t c d) Q =
      fun h => Safe ((p.pull (read t c)).run I n) d h Q :=
    funext fun h => propext (p.fundamental I t c n d h Q).symm
  exact ⟨_,(weakestIff ..).mpr e,fun _ k => ((weakestIff ..).mp k).trans e.symm⟩

/-- Transport the loop first or reindex its computed result. No
assumption on the observability of events other than result and heap. -/
theorem transport (t : Tel G) (c : Col D t) (n : N) (d : D) (h : H) :
    eval ((p.pull (read t c)).run I n) d h =
    eval (walk (read t c) (p.run I n)) d h := by
  rw [natural]
  let s := read t c
  have test (x : V n (s d)) (k : H) :
      eval ((p.pull s).run I n) d h = some (x,k) ↔ eval (p.run I n) (s d) h = some (x,k) := by
    let Q := fun (v : V n (s d)) (l : H) => v = x ∧ l = k
    have e := p.fundamental I t c n d h Q
    have a := congrFun (congrFun (congrFun (congrFun (p.coincide I (@id G)) n) (s d)) Q) h
    have eq : p.pull id = p := by
      cases p
      simp only [Loop.pull,identity]
      congr 1
      funext m
      exact identity _
    rw [eq] at a
    rw [← point]
    apply e.trans
    change (p.rights I).val n (id (s d)) Q h ↔ _
    rw [← a]
    constructor
    · rintro ⟨_,_,r,⟨rfl,rfl⟩⟩
      exact r
    · exact fun r => ⟨_,_,r,rfl,rfl⟩
  cases e : eval ((p.pull (read t c)).run I n) d h with
  | some z => exact ((test _ _).mp e).symm
  | none =>
    cases r : eval (p.run I n) (read t c d) h with
    | none => rfl
    | some z =>
      have a := (test _ _).mpr r
      unfold s at a
      rw [e] at a
      cases a
end Universality

namespace Universality
open CompositionOrigin.Comprehension
variable {G D E : Type} {A : G → Type}

/-- The very same extension used by walk in each iteration satisfies
the pullback property, also for arbitrary (non-injective) maps. -/
def reindex (s : D → G) (r : E → D) (q : E → Sigma A)
    (e : ∀ x, s (r x) = (q x).1) :
    Universal (fun f : E → Sigma (A ∘ s) =>
      ∀ x, (f x).1 = r x ∧ Binding.Derived.keep s A (f x) = q x) := by
  let f : E → Sigma (A ∘ s) := fun x =>
    ⟨r x,cast (congrArg A (e x).symm) (q x).2⟩
  have a : ∀ x, (f x).1 = r x ∧ Binding.Derived.keep s A (f x) = q x :=
    fun x => ⟨rfl,Sigma.ext (e x) (cast_heq ..)⟩
  refine ⟨f,a,?_⟩
  intro g b
  obtain ⟨_,_,u⟩ := pullback A s r q e
  exact (u g b).trans (u f a).symm
end Universality
