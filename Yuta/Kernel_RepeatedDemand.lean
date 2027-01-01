import Yuta.Kernel_EnvironmentAdmission
import Yuta.Kernel_Unfold

/-! Repetition scales the demand x while leaving the surrounding demand r intact. -/
namespace Yuta.Decision.Total.Repeat
open Yuta.Typing (MayShare TypesWith Listed Normal)
open Yuta.Typing.Ordered (asSig)
open Yuta.Term Yuta.Metatheory YutaUsage
open Yuta.Typing (Budget Reusable)

variable {g : Ctx} {x r : Uses}

def copies (x r : Uses) : Nat → Uses
  | 0 => r
  | n+1 => plus x (copies x r n)

/-- A concrete repetition is scalar multiplication in both channels.
The surrounding demand is outside the multiplication. -/
theorem copies_eq (x r : Uses) (n : Nat) :
    copies x r n = plus (times (⟨fun _ => clip n,fun _ _ _ => Nat.le_refl _⟩ : D) x) r := by
  induction n with
  | zero =>
    funext i
    change r i = (0 : D) * x i + r i
    rw [Rig.zm,Rig.za]
  | succ n ih =>
    rw [copies,ih]
    let a : D := ⟨fun _ => clip n,fun _ _ _ => Nat.le_refl _⟩
    have next : (⟨fun _ => clip (n+1),fun _ _ _ => Nat.le_refl _⟩ : D) = 1 + a := by
      unfold a
      match n with | 0 | 1 | _+2 => rfl
    rw [next]
    funext i
    change x i + (a * x i + r i) = (1 + a) * x i + r i
    rw [Rig.mc (1+a),Rig.dist,Rig.mc (x i) 1,Rig.om,Rig.mc (x i) a,Rig.aa]

/-- Every grade has a representative count. Testing all permitted
counts is equivalent to checking that single grade. -/
theorem counts (q : Q) :
    Budget g (plus (times (⟨fun _ => q,fun _ _ _ => Nat.le_refl _⟩ : D) x) r) ↔
      ∀ n, Usage.Small (clip n) q → Budget g (copies x r n) := by
  constructor
  · intro paid n h
    rw [copies_eq]
    exact Budget.scalars.mp paid _ fun _ => h
  · intro all
    have eq : clip (rank q) = q := by cases q <;> rfl
    have paid := all (rank q) ((Usage.small_iff ..).mpr (.inl eq))
    rwa [copies_eq,eq] at paid

/-- A nonempty schedule pays the first bill. Further calls require
absorption of the captures, with the surrounding bill unchanged. -/
theorem extra (n : Nat) :
    Budget g (copies x r (n+1)) ↔ (n = 0 ∨ Reusable g x) ∧ Budget g (plus x r) := by
  cases n with
  | zero => simp [copies]
  | succ n =>
    rw [copies_eq]
    simpa only [clip,Nat.succ_ne_zero,false_or,forall_const] using
      (Usage.call_budget (g := g) (x := x) (r := r) .many)

/-- Exact public call counts, including zero for a reusable closure.
The argument is supplied anew, so only the outer demand is repeated. -/
theorem lambda_iff {g : Ctx} {k : Calls} {b u} :
    (Yuta.Admission.Demand.closure true (Reusable g) k b u ∧ Budget g (plus (tail u) r)) ↔
      Fits b (u 0) ∧ ∀ n, Usage.Small (clip n) k.val → Budget g (copies (tail u) r n) := by
  simp only [Yuta.Admission.Demand.closure,forall_const,and_assoc]
  exact and_congr_right fun _ => (Usage.call_budget k).symm.trans (counts k.val)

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

#print axioms copies_eq
#print axioms counts
#print axioms extra
#print axioms Usage.lambda_budget
#print axioms lambda_iff
#print axioms share_iff
#print axioms triggerOnly
end Yuta.Decision.Total.Repeat
