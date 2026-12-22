import research.IndexedRows

namespace PublicRows
open YutaRun Direct Meaning Tests.Direct

-- A provider has one abstract state space. A client may observe only
-- a specified quotient of it. The index is part of that public view.
structure API (A : Type) where
  Obs : Type
  observe : List A → Obs
  index : Obs → Nat
  correct : ∀ xs, index (observe xs) = xs.length

variable {A B C : Type}
def extent (A : Type) : API A := ⟨Nat,List.length,id,fun _ => rfl⟩
def exposed (A : Type) : API A := ⟨List A,id,List.length,fun _ => rfl⟩

def Respects (s : API A) (f : List A → B) :=
  ∀ x y, s.observe x = s.observe y → f x = f y

theorem indexVisible (s : API A) : Respects s List.length := by
  intro x y e
  rw [← s.correct,← s.correct y,e]

-- Factor on reachable observations only. No inhabitant of an arbitrary
-- output type and no behavior for unreachable observations is needed.
abbrev Reach (s : API A) := {o : s.Obs // ∃ xs, s.observe xs = o}
def expose (s : API A) (x : List A) : Reach s := ⟨_,x,rfl⟩
theorem factors (s : API A) (f : List A → B) :
    Respects s f ↔ ∃ g : Reach s → B, ∀ xs, g (expose s xs) = f xs := by
  constructor
  · intro ok
    refine ⟨fun o => f (Classical.choose o.property),fun xs => ok _ _ ?_⟩
    exact Classical.choose_spec (expose s xs).property
  · rintro ⟨g,h⟩ x y e
    exact (h x).symm.trans ((congrArg g (Subtype.ext e)).trans (h y))

theorem compose (s : API A) {f : List A → B} (ok : Respects s f) (g : B → C) :
    Respects s (g ∘ f) := fun x y h => congrArg g (ok x y h)

-- Opening one layer returns the whole abstract tail, not the private
-- representation of the tail.
def openOne : List A → Option (A × List A)
  | [] => none
  | x::xs => some (x,xs)

def closeOne : Option (A × List A) → List A
  | none => []
  | some (x,xs) => x::xs

theorem restore (xs : List A) : closeOne (openOne xs) = xs := by cases xs <;> rfl

theorem opening (s : API A) :
    Respects s openOne ↔ ∀ x y, s.observe x = s.observe y → x = y := by
  constructor
  · intro h x y e
    simpa [restore] using congrArg closeOne (h x y e)
  · intro h x y e; exact congrArg openOne (h x y e)

theorem exposedAll (f : List A → B) : Respects (exposed A) f :=
  fun _ _ e => congrArg f e
theorem hidden : ¬ Respects (extent Bool) openOne := by
  intro h
  have bad := h [true] [false] rfl
  contradiction

-- Preserving the length index suffices for the length-only interface.
theorem reorder (f : List A → B) (h : Respects (extent A) f) (xs : List A) :
    f xs = f xs.reverse := h _ _ (List.length_reverse ..).symm
example : openOne [true,false] ≠ openOne [true,false].reverse := by decide

-- Same disclosure, separate nominal keys, even when shapes coincide.
structure Signature (Key A : Type) where
  api : Key → API A
structure Package {Key A : Type} (s : Signature Key A) (k : Key) where
  repr : Type
  put : List A → repr
  read : repr → (s.api k).Obs
  law : ∀ xs, read (put xs) = (s.api k).observe xs

variable {Key : Type} {s : Signature Key A} {k : Key}
theorem exchange (p q : Package s k) (x : List A) (f : (s.api k).Obs → B) :
    f (p.read (p.put x)) = f (q.read (q.put x)) := by rw [p.law,q.law]

-- An abstract component may keep only a count; this does not give
-- an implementation of structural case.
def sig : Signature Bool Bool := ⟨fun _ => extent Bool⟩
def countOnly : Package sig false := ⟨Nat,List.length,id,fun _ => rfl⟩
def entire : Package sig false := ⟨List Bool,id,List.length,fun _ => rfl⟩
theorem independent : sig.api false = sig.api true ∧ (false : Bool) ≠ true := ⟨rfl,by decide⟩


-- An operational interface needs closure under future calls: equal
-- observations now are insufficient if an update reveals hidden data.
def Preserves (s : API A) (u : List A → List A) :=
  Respects s (s.observe ∘ u)

theorem after (s : API A) {u : List A → List A} {f : List A → B}
    (hu : Preserves s u) (hf : Respects s f) : Respects s (f ∘ u) :=
  fun x y h => hf _ _ (hu x y h)

theorem history (s : API A) (us : List (List A → List A))
    (ok : ∀ u ∈ us, Preserves s u) {f : List A → B} (hf : Respects s f) :
    Respects s (fun xs => f (us.foldl (fun ys u => u ys) xs)) := by
  induction us with
  | nil => exact hf
  | cons u us ih =>
    exact after s (u := u) (f := fun xs => f (us.foldl (fun ys v => v ys) xs)) (ok u (by simp)) (ih (fun _ h => ok _ (.tail _ h)))

theorem prepend (a : A) : Preserves (extent A) (List.cons a) := by
  intro x y h
  exact congrArg Nat.succ h

def leak (xs : List Bool) := if xs.head? = some true then xs else []
theorem future : ¬ Preserves (extent Bool) leak := by
  intro h
  have bad := h [true] [false] rfl
  contradiction

end PublicRows
