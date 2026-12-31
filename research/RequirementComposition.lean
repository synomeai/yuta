import research.OutcomePreconditions

/-! A context may explicitly fail, have no outcome, or return several values.
`Needs` applies the relational weakest precondition to all these outcomes.
`chain_iff` accounts for paths lost when composing successes alone. -/

namespace Yuta.Decision.Requirements
open Yuta.B6
variable {X Y Z : Type}

abbrev Context (X Y : Type) := Yuta.Relational.Rel X (Option Y)
def Good (p : Y → Prop) : Option Y → Prop
  | none => False
  | some y => p y

def Needs (c : Context X Y) (p : Y → Prop) (x : X) :=
  Policy.wp c (Good p) x

/-- Separate absence of explicit failure from total correctness on successes. -/
theorem needs_iff (c : Context X Y) (p : Y → Prop) (x : X) :
    Needs c p x ↔ ¬ c x none ∧ Policy.wp (fun a y => c a (some y)) p x := by
  constructor
  · rintro ⟨⟨_|y,h⟩,all⟩
    · exact False.elim (all none h)
    · exact ⟨all none, ⟨y,h⟩, fun z => all (some z)⟩
  · rintro ⟨no,⟨y,h⟩,all⟩
    exact ⟨⟨_,h⟩,fun | none,e => (no e).elim | some z,e => all z e⟩

/-- A possible failure invalidates every success at the same input. -/
def safeOutcomes (c : Context X Y) : Yuta.Relational.Rel X Y :=
  fun x y => ¬ c x none ∧ c x (some y)

theorem needs_safe (c : Context X Y) (p : Y → Prop) (x : X) :
    Needs c p x ↔ Policy.wp (safeOutcomes c) p x := by
  refine (needs_iff ..).trans ?_
  constructor
  · rintro ⟨no,⟨y,h⟩,all⟩
    exact ⟨⟨y,no,h⟩,fun z e => all z e.2⟩
  · rintro ⟨⟨y,no,h⟩,all⟩
    exact ⟨no,⟨y,h⟩,fun z e => all z ⟨no,e⟩⟩

/-- Total-correctness queries recover just the safe outcomes. A blocked
command and one admitting an explicit failure pass the same tests. -/
theorem sameNeeds (c : Context X Y) (d : Context Z Y) (x : X) (y : Z) :
    (∀ p, Needs c p x ↔ Needs d p y) ↔
    ∀ z, safeOutcomes c x z ↔ safeOutcomes d y z :=
  (forall_congr' fun p =>
    ⟨fun h => (needs_safe c p x).symm.trans (h.trans (needs_safe d p y)),
     fun h => (needs_safe c p x).trans (h.trans (needs_safe d p y).symm)⟩).trans
    (Policy.separates _ _ _ _)

def Sufficient (c : Context X Y) (p : Y → Prop) (q : X → Prop) :=
  ∀ x, q x → (∃ y, c x (some y)) ∧ ¬ c x none ∧ ∀ y, c x (some y) → p y

theorem weakest (c : Context X Y) (p : Y → Prop) (q : X → Prop) :
    Sufficient c p q ↔ ∀ x, q x → Needs c p x :=
  forall_congr' fun x => imp_congr_right fun _ =>
    and_left_comm.trans (needs_iff c p x).symm

def graph (f : X → Option Y) : Context X Y := fun x o => f x = o

theorem graph_iff (f : X → Option Y) (p : Y → Prop) (x : X) :
    Needs (graph f) p x ↔ Good p (f x) :=
  ⟨fun h => h.2 _ rfl,fun h => ⟨⟨_,rfl⟩,fun _ e => (show f x = _ from e) ▸ h⟩⟩

/-- On a deterministic command the two presentations coincide. -/
theorem graph_pre (f : X → Option Y) (p : Y → Prop) (x : X) :
    Needs (graph f) p x ↔ Yuta.Foundation.OutcomeWP.pre f p x := by
  refine (needs_safe ..).trans (Iff.trans ?_ (Yuta.Foundation.OutcomeWP.relational ..).symm)
  apply (Policy.separates _ _ x x).mpr
  intro y
  exact ⟨And.right, fun h => ⟨fun fail => Option.some_ne_none y (h.symm.trans fail),h⟩⟩

/-- An explicit failure masks even a simultaneous success. -/
theorem failureMasks :
    let blocked : Context Unit Unit := fun _ _ => False
    let mixed : Context Unit Unit := fun _ _ => True
    (∃ y, mixed () (some y)) ∧ (∀ p, Needs blocked p () ↔ Needs mixed p ()) := by
  intro blocked mixed
  refine ⟨⟨(),trivial⟩,(sameNeeds ..).mpr fun _ => ?_⟩
  exact ⟨fun h => h.2.elim,fun h => (h.1 trivial).elim⟩

/-- Universal correctness alone accepts an empty relation. -/
theorem vacuous :
    let c : Context Unit Unit := fun _ _ => False
    (∀ o, c () o → Good (fun _ => True) o) ∧ ¬ Needs c (fun _ => True) () :=
  ⟨fun _ h => h.elim,fun ⟨⟨_,h⟩,_⟩ => h⟩

/-- One correct result cannot excuse another incorrect result. -/
theorem lucky :
    let c : Context Unit Bool := fun _ o => o ≠ none
    (∃ y, c () (some y) ∧ y = true) ∧ ¬ Needs c (fun y => y = true) () :=
  ⟨⟨true,by decide,rfl⟩,fun h => Bool.false_ne_true (h.2 (some false) (by decide))⟩

-- Composition of relational successes alone can discard a failed path.
def successes (c : Context X Y) (d : Context Y Z) : Context X Z :=
  Yuta.Relational.seq (fun x y => c x (some y)) d

/-- Preserve an explicit failure of the first stage and mark a reachable
second stage without outcomes as a failure. -/
def chain (c : Context X Y) (d : Context Y Z) : Context X Z :=
  fun x o => successes c d x o ∨
    (o = none ∧ (c x none ∨ ∃ y, c x (some y) ∧ ¬ ∃ r, d y r))

/-- A deterministic stage always reports an outcome, possibly none.
Consequently relational composition agrees with bind on the entire graph. -/
theorem chain_graph (f : X → Option Y) (g : Y → Option Z) :
    chain (graph f) (graph g) = graph (fun x => (f x).bind g) := by
  funext x o
  cases h : f x <;> simp [chain,successes,Yuta.Relational.seq,graph,h,eq_comm]

theorem chain_iff (c : Context X Y) (d : Context Y Z) (p : Z → Prop) (x : X) :
    Needs (chain c d) p x ↔ Needs c (Needs d p) x := by
  rw [needs_iff c, show Needs d p = Policy.wp d (Good p) from rfl,
    Policy.guardNeeded]
  constructor
  · rintro ⟨⟨o,path⟩,all⟩
    have no : ¬ chain c d x none := all none
    refine ⟨fun fail => no (.inr ⟨rfl,.inl fail⟩), ⟨?_,fun r h => all r (.inl h)⟩, ?_⟩
    · rcases path with ok | ⟨rfl,bad⟩
      · exact ⟨o,ok⟩
      · exact (no (.inr ⟨rfl,bad⟩)).elim
    · intro y reachable
      exact Classical.byContradiction fun blocked => no (.inr ⟨rfl,.inr ⟨y,reachable,blocked⟩⟩)
  · rintro ⟨no,⟨⟨o,path⟩,all⟩,enabled⟩
    refine ⟨⟨o,.inl path⟩,?_⟩
    rintro r (ok | ⟨rfl,fail | ⟨y,reachable,blocked⟩⟩)
    · exact all r ok
    · exact no fail
    · exact blocked (enabled y reachable)

def choose : Context Unit Bool := fun _ o => o ≠ none
def stuck : Context Bool Unit := fun b o => b = true ∧ o = some ()

/-- Dropping the blocked branch at false makes the composite appear safe. -/
theorem lostPath :
    Needs (successes choose stuck) (fun _ => True) () ∧
    ¬ Needs choose (Needs stuck (fun _ => True)) () := by
  refine ⟨⟨⟨some (),true,by unfold choose; decide,rfl,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨_,_,_,rfl⟩; trivial
  · intro h
    obtain ⟨_,e,_⟩ := (show Needs stuck _ false from h.2 (some false) (by unfold choose; decide)).1
    contradiction

#print axioms graph_pre
#print axioms chain_iff
#print axioms lostPath
end Yuta.Decision.Requirements

namespace Yuta.Information
open Yuta.Decision.Requirements
variable {X M N Y : Type}
theorem residual (send : X → M) (c : Context X N) (d : Context N Y) (p : Y → Prop) :
    Keeps send (Needs (chain c d) p) ↔ Keeps send (Needs c (Needs d p)) := by
  rw [show Needs (chain c d) p = Needs c (Needs d p) from funext fun x => propext (chain_iff c d p x)]
end Yuta.Information
