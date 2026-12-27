import research.ResourceOrigin.Structural
import research.ResourceOrigin.Projection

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

def describe : Mode → Slot
  | .index | .copied => ⟨none,true⟩
  | .pass .linear => ⟨some true,true⟩
  | .pass .erased => ⟨some false,true⟩
  | .pass .reuse => ⟨some true,false⟩
  | .pass .ghostReuse => ⟨some false,false⟩

def Legal (s : Slot) (w : Paths) :=
  balance s.meter s.supply.toList.length w.length ∧
  balance s.meter (s.supply.toList.count true) (w.count true)

def Accept (m : Mode) := Legal (describe m)

private theorem singleton (b : Bool) (w : Paths) :
    Legal ⟨some b,true⟩ w ↔ w = [b] := by
  match w with
  | [] => simp [Legal,balance]
  | [x] => cases x <;> cases b <;> simp [Legal,balance]
  | x::y::t => simp [Legal,balance]

theorem path (m : Mode) (w : Paths) : Accept m w ↔ allows (policy m) w := by
  cases m with
  | index | copied =>
    simp [Accept,describe,Legal,balance,policy,allows]
    intro h; simp [h]
  | pass p =>
    cases p with
    | linear | erased => exact singleton _ _
    | ghostReuse => simp [Accept,describe,Legal,balance,policy,allows,List.count_eq_zero]
    | reuse => simp [Accept,describe,Legal,balance,policy,allows]

theorem original (m : Mode) (w : Paths) :
    Accept m w ↔ Closure.Least Rule (policy m,w) := by rw [permission,path]

def permit (m : Mode) (x : Shape) := Accept m (rep x)
theorem permit_iff (m : Mode) (x : Shape) :
    permit m x ↔ permits (policy m) x := by rw [permit,path,reflect,onto]

def Carries (m : Mode) := (describe m).supply.isSome
def Open (m : Mode) := Carries m = true ∧ (describe m).meter = false

theorem carries (m : Mode) : Carries m = active m := by
  cases m with
  | index | copied => rfl
  | pass b => cases b <;> rfl

theorem copiesPath (m : Mode) :
    Open m ↔ ∃ b, Accept m [b,b] := by
  simp only [path]
  cases m with
  | index | copied => simp [Open,Carries,describe,allows,policy]
  | pass b =>
    cases b <;> simp [Open,Carries,describe,allows,policy]

theorem discards (m : Mode) :
    Open m ↔ Carries m = true ∧ Accept m [] := by
  simp only [path]
  cases m with
  | index | copied => simp [Open,Carries,describe,allows,policy]
  | pass b => cases b <;> simp [Open,Carries,describe,allows,policy]

theorem noCreation {m : Mode} {w : Paths} (h : Accept m w)
    (z : true ∉ (describe m).supply.toList) : true ∉ w := by
  have c := List.count_eq_zero_of_not_mem z
  exact List.count_eq_zero.mp ((h.2 (.inr c)).trans c)

theorem privateLive (w : Paths) : Accept (.pass .linear) w ↔ w = [true] := singleton true w
theorem privateHidden (w : Paths) : Accept (.pass .erased) w ↔ w = [false] := singleton false w

end Yuta.Structural
