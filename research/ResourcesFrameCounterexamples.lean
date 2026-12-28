import research.ResourcesFrameExtension

/-! Counterexamples for `Frames`: a step with a compatible result that loses
the frame, safe rules with no deterministic extension, and a state that is
compatible with every frame but that no step reaches. From Tests/Principles.lean
(tag archive/before-proof-cleanup). -/
namespace Frames.Tests

-- false = no claim, true = a claim. Both models expose the same read.
def excl : Extension Bool where
  empty := false
  add a b := if a && b then none else some (a || b)
  seed := by decide
  swap := by decide

def shared : Extension Bool where
  empty := false
  add a b := some (a || b)
  seed := by decide
  swap := by decide

def read : Step Bool Unit := fun x _ y => x = true ∧ y = true
def drop : Step Bool Unit := fun x _ y => x = true ∧ y = false

theorem readLocal (e : Extension Bool) (h : ∀ f z, e.add f true = some z → z = true) :
    Local e read := by
  rintro _ _ _ f z ⟨rfl,rfl⟩ j
  exact ⟨z,j,h f z j,h f z j⟩

theorem sameBehavior :
    Local excl read ∧ Local shared read ∧ excl.add true true ≠ shared.add true true :=
  ⟨readLocal _ (by unfold excl; decide),readLocal _ (by unfold shared; decide),by decide⟩

theorem dropLocal : Local excl drop := by
  rintro _ _ _ f z ⟨rfl,rfl⟩ j
  cases f <;> simp [excl] at j
  subst z
  exact ⟨false,rfl,rfl,rfl⟩

theorem sameAlgebra : Local excl read ∧ Local excl drop ∧ read ≠ drop := by
  refine ⟨sameBehavior.1,dropLocal,?_⟩
  intro h
  have x : read true () true := ⟨rfl,rfl⟩
  rw [h] at x
  exact Bool.noConfusion x.2

-- The transition has a compatible output but loses a shared frame.
theorem lostFrame : Safe shared true false ∧ ¬ Local shared drop := by
  constructor
  · intro f z _
    exact ⟨_,rfl⟩
  · intro h
    obtain ⟨w,e,_,v⟩ := h (x := true) (a := ()) (y := false) (f := true) (z := true)
      ⟨rfl,rfl⟩ rfl
    subst w
    contradiction

-- One primitive rule for each input, and each is safe; frame closure
-- nevertheless forces two different results on true.
def reset : Step Bool Unit := fun _ _ y => y = false

theorem clash :
    Determinate reset ∧ (∀ ⦃x a y⦄, reset x a y → Safe excl x y) ∧
    ¬ ∃ q, Local excl q ∧ Determinate q ∧ ∀ ⦃x a y⦄, reset x a y → q x a y := by
  refine ⟨fun _ _ _ _ h k => Eq.trans h (Eq.symm k),?_,?_⟩
  · intro x a y h f z _
    change y = false at h
    subst y
    exact ⟨_,excl.seed f⟩
  · rw [deterministicExtension]
    rintro ⟨_,d⟩
    have l : lift excl reset true () true := ⟨false,false,true,rfl,rfl,rfl⟩
    have r : lift excl reset true () false := ⟨true,false,false,rfl,rfl,rfl⟩
    exact Bool.noConfusion (d l r)

-- Two half permissions: read on either share, write with both.
def shares : Extension (Fin 3) where
  empty := 0
  add a b := if h : a.val + b.val < 3 then some ⟨_,h⟩ else none
  seed := by decide
  swap := by decide

def useAt (n : Nat) : Step (Fin 3) Unit := fun x _ y => n ≤ x.val ∧ x = y
theorem useLocal (n : Nat) : Local shares (useAt n) := by
  rintro x _ _ f z ⟨h,rfl⟩ j
  refine ⟨z,j,?_,rfl⟩
  simp [shares] at j
  obtain ⟨_,rfl⟩ := j
  simp; omega

example : shares.add 1 1 = some 2 := rfl
example : ¬ useAt 2 1 () 1 := by unfold useAt; decide
example : useAt 2 2 () 2 := by unfold useAt; decide
example : ∃ i k w, useAt 1 2 () i ∧ useAt 1 i () w ∧ useAt 1 2 () k ∧
    useAt 1 k () w ∧ shares.add 1 1 = some w :=
  square (useLocal 1) (x := 1) (u := 1) ⟨by decide,rfl⟩ ⟨by decide,rfl⟩ rfl

-- Exhaust all deterministic partial one-label operations on two states.
def values : List (Option Bool) := [none,some false,some true]
def tables := values.flatMap fun a => values.map fun b => fun x : Bool => if x then b else a

def test (e : Extension Bool) (f : Bool → Option Bool) :=
  [false,true].all fun x => [false,true].all fun g =>
    match f x, e.add g x with
    | some y, some z => (e.add g y).isSome && f z == e.add g y
    | _, _ => true

#guard (tables.length, tables.countP (test excl),tables.countP (test shared),
  tables.countP (fun f => test excl f && test shared f)) == (9,4,4,3)

-- Exact specialization to the ticket protocol from the preceding experiment.
open Frames.Heap Recovery.Authority

def transition (s : Cell) (r : Recovery.Authority.Request) := move s r.1 r.2

example {I : Type} [DecidableEq I] (i : I) (h k : Heap I Cell) (r : Recovery.Authority.Request) :
    lift (heaps I Cell).extensions (rule transition i) h r k ↔
      localUpdate h i (fun s => move s r.1 r.2) = some k :=
  reconstruct transition i h r k

-- Spatial compatibility cannot forbid forging a committed state.
theorem spatiallyAllowed (t : Recovery.Boundary.Ticket) :
    Safe (heaps Unit Cell).extensions
      (single () ⟨t,.revoked⟩) (single () ⟨t,.committed⟩) ∧
    move ⟨t,.revoked⟩ t .commit = none := by
  refine ⟨?_,by simp [move,edge]⟩
  intro g h z
  have sep := (merged.mp z).1
  refine ⟨_,merged.mpr ⟨?_,rfl⟩⟩
  intro i
  cases i
  exact .inl ((sep ()).resolve_right (by simp [single,writeAt]))

end Frames.Tests
