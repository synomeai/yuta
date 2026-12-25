import research.CSZ.Boundary
import research.RequirementCases

namespace BoundaryCases
open Boundary

-- Two independent toggles. A single observer may combine both.
def parity (w : List Bool) (_ : Unit) := w.length % 2
theorem independentUpdates : Joint parity id := by
  apply (split parity id).mpr
  rintro a b ⟨p,q,h⟩
  exact False.elim (h (by funext; simp [parity]))

theorem coupledDecision (c : Bool ⊕ Unit → Bool) (ok : Private parity c) :
    c (.inl false) = c (.inl true) := by
  have hit (a : Bool) : touches parity a () := ⟨[],[],by decide +revert⟩
  have same (a : Bool) := (privateCut parity c).mp ok (.inl a) (.inr ()) (hit a)
  exact (same false).trans (same true).symm

-- Replacing the guard by a constant output loses a dependency.
def enabled (w : List Bool) (a : Bool) := a || w.contains true
example : touches enabled true false := ⟨[],[],by decide⟩
example : ¬ touches enabled false true := by
  rintro ⟨p,q,h⟩
  simp [enabled] at h

-- Legal joint configurations can carry common information without an alias.
example : determined (fun b : Bool => (b,())) id ∧
    determined (fun b : Bool => ((),b)) id := by
  simp [determined]

-- All-payload guarantee for the two layout conventions.
def layout {α : Type} (rev : Bool) (p : α × α) := if rev then p.swap else p
theorem compatibility (writer reader : Bool) :
    (∀ p : Bool × Bool, layout reader (layout writer p) = p) ↔ writer = reader := by
  constructor
  · intro h
    have e := h (false,true)
    cases writer <;> cases reader <;> simp_all [layout]
  · rintro rfl p
    cases writer <;> rfl
theorem migrate {α : Type} (old new : Bool) (p : α × α) :
    layout new (layout (xor old new) (layout old p)) = p := by
  cases old <;> cases new <;> rfl

open YutaLang
def package (rev : Bool) : E (YutaRun.Code × YutaRun.Code) := do
  let blocks ← parse (include_str "../RequirementCodec.yuta")
  let pkg ← load 64 blocks "Codec"
  let ids := if rev then ["Impl.SaveRev","Impl.ReadRev","Proof.Rev"]
    else ["Impl.Save","Impl.Read","Proof.Both"]
  let out ← assemble 64 pkg ids
  let some (.pair enc (.pair dec .absent)) := YutaRun.emit out.plan | throw "layout"
  return (enc,dec)

def call (f : YutaRun.Code) (p : YutaRun.Value) :=
  YutaRun.eval 128 [p] (.app (.app f .absent) (.slot 0))

-- The only object passed from the old assembly to the new one is the stored value.
def upgrade (old new repair : Bool) (a b : UInt8) : E (Bool × Bool) := do
  let (enc,_) ← package old
  let stored ← call enc (.pair (.atom .left a) (.atom .right b))
  let (_,dec) ← package new
  let .pair x y := stored | throw "storage"
  let input := if repair && old != new then YutaRun.Value.pair y x else stored
  let .pair (.atom i u) (.atom j v) ← call dec input | throw "result"
  return (u == a && v == b, i == .left && j == .right)

def check (old new repair : Bool) (a b : UInt8) :=
  match upgrade old new repair a b with
  | .error _ => false
  | .ok (bytes,origin) =>
    let good := repair || old == new
    bytes == (good || a == b) && origin == good

#guard [false,true].all fun old => [false,true].all fun new =>
  [false,true].all fun repair => [(0,255),(42,42),(19,0)].all fun (a,b) =>
    check old new repair a b

#guard RequirementCases.classify ["Impl.Save","Impl.ReadRev","Proof.Both"] ==
  "Proof.Both needs Impl.Read"

#print axioms Boundary.split
#print axioms Boundary.support
#print axioms Boundary.forced
#print axioms Boundary.least
#print axioms Boundary.common
end BoundaryCases

namespace BoundaryCases
open Boundary
def advance (s : Nat) (a : Bool) := if a then (s+1)%3 else 0
def alarm (w : List Bool) (_ : Unit) := decide (w.foldl advance 0 = 2)
example (s : Nat) :
    (advance (advance s true) false = 2 ↔ advance (advance s false) true = 2) := by
  simp [advance]
example : conflict alarm false true :=
  ⟨[],[true],fun h => Bool.false_ne_true (congrFun h ()).symm⟩

-- Shared toggle and two private counters agree on every sequence.
theorem indistinguishable (w : List Bool) :
    w.length % 2 = ((w.filter id).length + (w.filter (other id)).length) % 2 := by
  have h : w.length = (w.filter id).length + (w.filter (other id)).length := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      cases a <;> simp [other] at ih ⊢ <;> omega
  rw [h]
#print axioms Boundary.legalSplit
#print axioms Boundary.inseparable
end BoundaryCases
