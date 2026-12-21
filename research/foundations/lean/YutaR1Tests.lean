import YutaR1
namespace Yuta.R1.Tests
open Ability Probe

-- One round. Nonempty inputs and legal choices in each example.
abbrev Rel := Bool → Bool → Bool
def free : Rel := fun _ _ => true
def onlyZero : Rel := fun _ a => !a
def matchBit : Rel := fun x a => x == a
def one : Rel := fun _ a => a
def ok (both control see : Bool) (legal goal : Rel) : Bool :=
  let bits := [false,true]
  let worlds := if both then bits else [false]
  if control then
    bits.any fun a => bits.any fun b =>
      worlds.all fun x =>
        let y := if see && x then b else a
        legal x y && goal x y
  else
    worlds.all fun x => bits.all fun a => !(legal x a) || goal x a

theorem worlds : ok false true false free matchBit ≠ ok true true false free matchBit := by decide
theorem role : ok true true true free one ≠ ok true false true free one := by decide
theorem visibility : ok true true true free matchBit ≠ ok true true false free matchBit := by decide
theorem permission : ok true true true free one ≠ ok true true true onlyZero one := by decide
theorem objective : ok true true true onlyZero onlyZero ≠ ok true true true onlyZero one := by decide

-- Legal moves and the objective enter as a conjunction only for a controlled decision.
theorem merge (both see : Bool) (legal goal : Rel) :
    ok both true see legal goal =
    ok both true see free (fun w a => legal w a && goal w a) := by
  simp [ok,free]
theorem flip :
    ok true false false onlyZero onlyZero ≠
      ok true false false free (fun w a => onlyZero w a && onlyZero w a) := by decide

-- Full observation of each individual service misses shared dependence.
def left (_ : Bool) (z : Bool) := z
def right (shared z : Bool) := if shared then z else !z
theorem sameMarginals (g : Bool → Prop) :
    ((∀ z, g (left true z)) ↔ (∀ z, g (left false z))) ∧
    ((∀ z, g (right true z)) ↔ (∀ z, g (right false z))) := by
  refine ⟨Iff.rfl,fun h z => h (!z),fun h z => ?_⟩
  simpa [right] using h (!z)
theorem jointDiff : (∀ z, left true z = right true z) ∧
    ¬ (∀ z, left false z = right false z) := by decide

theorem noViewRecovery :
    locked (fun x : Bool => x) = locked (fun _ : Bool => ()) ∧
    ¬ (∀ u v : Bool, u = v ↔ () = ()) := by
  constructor
  · funext g
    apply propext
    rw [masked,masked]
  · intro h
    exact Bool.false_ne_true ((h false true).mpr rfl)

-- Ticket and terminal outcome are distinguished by availability of exits.
open K11.H.Boundary K11.H.Authority B9.Rights
theorem terminalProbe (t u : Ticket) (b c : Bool) :
    (∀ v d, May (cell t b) v (exitOp d) ↔ May (cell u c) v (exitOp d)) ↔
      t = u ∧ b = c := by
  constructor
  · intro h
    exact (legal _ _ _ _).mp ((h t b).mp ((legal _ _ _ _).mpr ⟨rfl,rfl⟩))
  · rintro ⟨rfl,rfl⟩
    exact fun _ _ => Iff.rfl
#print axioms exactBoundary
#print axioms complete
#print axioms bindLaw
#print axioms exactView
#print axioms terminalProbe
end Yuta.R1.Tests
#print axioms Yuta.R1.Ability.generalBoundary
#print axioms Yuta.R1.Ability.coloring
#print axioms Yuta.R1.Ability.finiteBase
#print axioms Yuta.R1.Ability.infiniteFailure
