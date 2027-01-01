import Yuta.Kernel_ResourceOrigin_Structural
import Yuta.Kernel_ResourceOrigin_Projection

namespace Yuta.Structural
open YutaUsage Origin

/-- Pull a legal client backwards along a substitution. -/
def Preserves {X Y : Type} (source : X → Prop) (target : Y → Prop) (f : Y → X) :=
  ∀ y, target y → source (f y)

theorem comp {X Y Z : Type} {p : X → Prop} {q : Y → Prop} {r : Z → Prop}
    {f : Y → X} {g : Z → Y} (a : Preserves p q f) (b : Preserves q r g) :
    Preserves p r (f ∘ g) := fun z h => a _ (b z h)

/-- Monitor both coordinates at a private position. At a public position
positive supply is unmetered. A missing capability cannot appear. -/
def balance (meter : Bool) (before after : Nat) : Prop :=
  (meter = true ∨ before = 0) → after = before

structure Slot where
  supply : Option Bool
  meter : Bool

def describe (m : Grant) : Slot :=
  ⟨if m.logical == 0 then none else some m.live, m.logical != .many⟩

private theorem description (m : Grant) : describe m = (match policy m with
  | .absent => ⟨none,true⟩
  | .exact b => ⟨some b,true⟩
  | .free b => ⟨some b,false⟩ : Slot) := by
  rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def Legal (s : Slot) (w : Paths) :=
  balance s.meter s.supply.toList.length w.length ∧
  balance s.meter (s.supply.toList.count true) (w.count true)

def Accept (m : Grant) := Legal (describe m)

private theorem singleton (b : Bool) (w : Paths) :
    Legal ⟨some b,true⟩ w ↔ w = [b] := by
  match w with
  | [] => simp [Legal,balance]
  | [x] => cases x <;> cases b <;> simp [Legal,balance]
  | x::y::t => simp [Legal,balance]

theorem path (m : Grant) (w : Paths) : Accept m w ↔ allows (policy m) w := by
  unfold Accept
  rw [description]
  cases policy m with
  | absent => simp [Legal,balance,allows]; intro h; simp [h]
  | exact b => exact singleton b w
  | free b => cases b <;> simp [Legal,balance,allows,List.count_eq_zero]

theorem original (m : Grant) (w : Paths) :
    Accept m w ↔ Closure.Least Rule (policy m,w) := by rw [permission,path]

def Carries (m : Grant) := (describe m).supply.isSome
def Open (m : Grant) := Carries m = true ∧ (describe m).meter = false

theorem carries (m : Grant) : Carries m = active m := by
  unfold Carries active
  rw [description]
  cases policy m <;> rfl

theorem open_iff (m : Grant) : Open m ↔ canRepeat m := by
  unfold Open Carries canRepeat
  rw [description]
  cases policy m <;> simp

theorem copiesPath (m : Grant) :
    Open m ↔ ∃ b, Accept m [b,b] := by
  simp only [path,open_iff,canRepeat]
  rcases policy m with _|(_|_)|(_|_) <;> simp [allows]

theorem discards (m : Grant) :
    Open m ↔ Carries m = true ∧ Accept m [] := by
  simp only [path,open_iff,canRepeat,carries,active]
  rcases policy m with _|(_|_)|(_|_) <;> simp [allows]

theorem noCreation {m : Grant} {w : Paths} (h : Accept m w)
    (z : true ∉ (describe m).supply.toList) : true ∉ w := by
  have c := List.count_eq_zero_of_not_mem z
  exact List.count_eq_zero.mp ((h.2 (.inr c)).trans c)

theorem privateLive (w : Paths) : Accept (.linear) w ↔ w = [true] := singleton true w
theorem privateHidden (w : Paths) : Accept (.erased) w ↔ w = [false] := singleton false w

end Yuta.Structural
