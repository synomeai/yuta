import research.EnvironmentAdmission
import Yuta.Kernel.Unfold

/-! Repetition scales the demand x while leaving the surrounding demand r intact. -/
namespace Yuta.Decision.Total.Repeat
open Yuta.Typing (MayShare TypesWith Listed Normal)
open Yuta.Typing.Ordered (asSig)
open Yuta.Term Yuta.Metatheory YutaUsage
open Yuta.Typing (Budget Reusable fitsAdd)

-- Two copies saturate each nonzero channel. The rest must meet its own
-- obligations even when the repeated demand is used zero times.
theorem doubleFits (m : Grant) (x r : D) :
    Fits m (x+(x+r)) ↔ m.weight + x = m.weight ∧ Fits m r := by
  have channel (a y w : Q) :
      Usage.Small (a+(a+y)) w ↔ (a ≠ 0 → w = .many) ∧ Usage.Small y w := by
    cases a <;> cases y <;> cases w <;> decide
  simp only [Usage.fits_iff,Usage.absorb_channels,← forall_and]
  exact forall_congr' fun c => channel (x.get c) (r.get c) (m.weight.get c)

theorem duplicate (m : Grant) (x r : D) (ok : Fits m (x+r)) :
    Fits m (x+(x+r)) ↔ m.weight + x = m.weight :=
  ⟨fun h => ((doubleFits ..).mp h).1, fitsAdd ok⟩

variable {frame g : Ctx} {x r : Uses}

theorem twice_eq (x r : Uses) :
    plus (times Grant.reuse.weight x) r = plus x (plus x r) := by
  have two : Grant.reuse.weight = 1 + 1 := Grade.ext fun c => by
    match c with | 0 | 1 => rfl
  rw [two]
  funext i
  change (1 + 1 : D) * x i + r i = x i + (x i + r i)
  rw [Rig.mc,Rig.dist,Rig.mc (x i) 1,Rig.om,Rig.aa]

theorem saturated_bill :
    Budget g (plus (times Grant.reuse.weight x) r) ↔ Reusable g x ∧ Budget g r := by
  rw [twice_eq]
  simp only [Budget,Reusable,Absorbs,id_eq,← forall_and]
  exact forall_congr' fun i => forall_congr' fun b => forall_congr' fun _ => doubleFits b.mode (x i) (r i)

theorem every_scalar :
    Budget g (plus (times Grant.reuse.weight x) r) ↔
    ∀ a : D, Budget g (plus (times a x) r) := by
  constructor
  · intro ok a i b e
    obtain ⟨reuse,paid⟩ := saturated_bill.mp ok
    exact fitsAdd (paid i b e) (reuse.scale a i b e)
  · exact fun h => h _

theorem twice (ok : InBudget frame (plus x r)) :
    Reusable frame x ↔ InBudget frame (plus x (plus x r)) := by
  rw [← Budget.iff_fin]
  refine forall_congr' fun i => forall_congr' fun b => forall_congr' fun e => ?_
  exact (duplicate _ _ _ (Budget.iff_fin.mpr ok i b e)).symm

def copies (x r : Uses) : Nat → Uses
  | 0 => r
  | n+1 => plus x (copies x r n)

theorem all_copies :
    Budget g (plus (times Grant.reuse.weight x) r) ↔ ∀ n, Budget g (copies x r n) := by
  constructor
  · intro ok n
    obtain ⟨h,base⟩ := saturated_bill.mp ok
    induction n with
    | zero => exact base
    | succ _ ih => exact fun i b e => fitsAdd (ih i b e) (h i b e)
  · intro ok
    rw [twice_eq]
    exact ok 2

theorem arbitrary (ok : InBudget frame (plus x r)) :
    Reusable frame x ↔ ∀ n, InBudget frame (copies x r n) := by
  simp only [twice ok,← Budget.iff_fin,← twice_eq,all_copies]

theorem lambda_budget (s : Yuta.Admission.Scope) (k : Calls) (b : Grant) (u : Uses) :
    (Yuta.Admission.Demand.closure true s k b u ∧ Budget s.frame (plus (tail u) r)) ↔
    Fits b (u 0) ∧ Budget s.frame (plus (times (if k = .many then Grant.reuse.weight else 1) (tail u)) r) := by
  have unit : times 1 (tail u) = tail u := funext fun _ => Rig.om _
  cases k with
  | once => simp [Yuta.Admission.Demand.closure,unit]
  | many =>
    simp only [Yuta.Admission.Demand.closure,forall_const,ite_true,all_copies,and_assoc]
    refine and_congr_right fun _ => ?_
    simp only [Budget.iff_fin]
    exact ⟨fun ⟨h,ok⟩ => (arbitrary ok).mp h,
      fun all => ⟨(arbitrary (all 1)).mpr all,all 1⟩⟩

theorem lambda_iff {s : Yuta.Admission.Scope} {k b u}
    (ok : InBudget s.frame (plus (tail u) r)) :
    Yuta.Admission.Demand.closure true s k b u ↔ Fits b (u 0) ∧
      (k = .many → ∀ n, InBudget s.frame (copies (tail u) r n)) := by
  simp only [Yuta.Admission.Demand.closure,arbitrary ok,forall_const]

def NeedsEvidence (m : Grant) := ∃ x, Fits m x ∧ x.get 0 = .many

theorem trigger (m : Grant) :
    (m.logical == .many) = true ↔ NeedsEvidence m := by
  rw [beq_iff_eq,← Grant.logical_eq]
  constructor
  · exact fun h => ⟨m.weight,fun i => ⟨bounds _ i,Nat.le_refl _⟩,h⟩
  · rintro ⟨x,fit,h⟩
    exact (Usage.small_iff ..).mp (Usage.fits_iff.mp fit 0) |>.elim (fun e => e.symm.trans h) id

theorem share_iff (d : Env) (g : Ctx) (b : Binder) :
    MayShare (TypesWith Listed (asSig d)) (Shareable d.data) g b ↔ (NeedsEvidence b.mode →
      ∃ n, Normal (TypesWith Listed (asSig d)) g b.ty n ∧ Shareable d.data n) := by
  unfold MayShare
  rw [← trigger]
  split <;> simp_all

-- A requested capability cannot manufacture its own type evidence.
theorem triggerOnly :
    ∃ b, NeedsEvidence b.mode ∧ ¬ MayShare (TypesWith Listed (asSig {})) (Shareable []) [Binder.index (.univ 0)] b :=
  ⟨⟨.reuse,.var 0⟩,(trigger _).mp (by decide),opaqueDenied⟩

#print axioms saturated_bill
#print axioms every_scalar
#print axioms twice_eq
#print axioms all_copies
#print axioms lambda_budget
#print axioms arbitrary
#print axioms lambda_iff
#print axioms share_iff
#print axioms triggerOnly
end Yuta.Decision.Total.Repeat
