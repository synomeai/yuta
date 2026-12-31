import research.ResourceSeparation
import research.AdmissionPreservation

namespace Yuta.Decision.Total.Repeat
open Yuta.Term Yuta.Metatheory YutaUsage

-- The ambient budget supplies the first legal placement. Existing
-- obligations outside the captured demand are never dropped.
set_option maxHeartbeats 1000000 in
theorem duplicate (m : Mode) (x r : D) (ok : Fits m (x+r)) :
    Fits m (x+(x+r)) ↔ m.weight.get 0 = .many ∨ x.get 0 = 0 := by
  revert ok
  rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases casesD r with rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases m with
    | index | copied => decide
    | pass p => cases p <;> decide

variable {frame : Ctx} {x r : Uses}

theorem twice (ok : InBudget frame (plus x r)) :
    FreeCapture frame x ↔ InBudget frame (plus x (plus x r)) :=
  forall_congr' fun i => (duplicate (frame.get i).mode (x i.val) (r i.val) (ok i)).symm

def copies (x r : Uses) : Nat → Uses
  | 0 => r
  | n+1 => plus x (copies x r n)

private theorem remove (m : Mode) (x r : D) (ok : Fits m (x+r))
    (cap : m.weight.get 0 = .many ∨ x.get 0 = 0) : Fits m r := by
  revert ok cap
  rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases casesD r with rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases m with
    | index | copied => decide
    | pass p => cases p <;> decide

theorem arbitrary (ok : InBudget frame (plus x r)) :
    FreeCapture frame x ↔ ∀ n, InBudget frame (copies x r n) := by
  constructor
  · intro h n
    cases n with
    | zero => exact fun i => remove _ _ _ (ok i) (h i)
    | succ n =>
      induction n with
      | zero => exact ok
      | succ n ih => exact (twice (r := copies x r n) ih).mp h
  · exact fun h => (twice ok).mpr (h 2)

theorem lambda_iff {d : Env} {g k b u}
    (ok : InBudget (resources d g) (plus (tail u) r)) :
    LambdaOK d g true k b u ↔ Fits b (u 0) ∧
      (k = .many → ∀ n, InBudget (resources d g) (copies (tail u) r n)) := by
  simp only [LambdaOK,arbitrary ok,forall_const]

def NeedsEvidence (m : Mode) :=
  m.consumes = true ∧ Fits m (m.weight + m.weight)

theorem trigger (m : Mode) :
    (m == .pass .reuse || m == .pass .ghostReuse) = true ↔ NeedsEvidence m := by
  unfold NeedsEvidence
  cases m with
  | index | copied => decide
  | pass p => cases p <;> decide

theorem share_iff (d : Env) (g : Ctx) (b : Binder) :
    MayShare d g b ↔ (NeedsEvidence b.mode →
      ∃ n, Normal d g b.ty n ∧ Shareable d.data n) := by
  unfold MayShare
  rw [← trigger]
  split <;> simp_all

-- A requested capability cannot manufacture its own type evidence.
theorem triggerOnly :
    ∃ b, NeedsEvidence b.mode ∧ ¬ MayShare {} [Binder.index (.univ 0)] b :=
  ⟨⟨.pass .reuse,.var 0⟩,(trigger _).mp (by decide),opaqueDenied⟩

#print axioms arbitrary
#print axioms lambda_iff
#print axioms share_iff
#print axioms triggerOnly
end Yuta.Decision.Total.Repeat
