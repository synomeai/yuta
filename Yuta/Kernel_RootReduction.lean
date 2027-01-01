import Yuta.Kernel_ExpressionSlot
import Yuta.Kernel_DerivationRules

namespace Yuta.Foundation
open Yuta.Term Yuta.Metatheory Yuta.Term.Expr Rules
open Yuta.Primitive (Stops)
open Yuta.Decision.Total (Normalizes)

/-- Three independent head rules. Positions are generated from the syntax. -/
inductive Head where
  | beta | pair | iota

inductive Compute (enable : Head → Prop) : Expr → Expr → Prop where
  | beta : enable .beta → Compute enable (.app (.lam k b a t) x) (Yuta.Term.subst [x] t)
  | pair : enable .pair → Compute enable (.split (.pack s x y) m t) (Yuta.Term.subst [y,x] t)
  | iota : enable .iota → bs[j]? = some b → p[j]? = some bits → bits.length = xs.length →
      Compute enable (.elim key p m bs (.intro key j xs)) (apps b (inputs key p m bs xs bits))
  | under : Slot f → Compute enable x y → Compute enable (f x) (f y)

def switches (e : Head → Prop) : Rule → Prop
  | .beta => e .beta
  | .pair => e .pair
  | .iota => e .iota
  | _ => True

variable {e : Head → Prop} {x y : Expr}

theorem unfoldSlots (p : Compute e x y) : Derive (switches e) x y := by
  induction p with
  | beta h => exact .beta h
  | pair h => exact .pair h
  | iota h a b c => exact .iota h a b c
  | under slot _ ih =>
    cases slot <;> constructor <;> first | trivial | exact ih

theorem foldSlots (p : Derive (switches e) x y) : Compute e x y := by
  induction p with
  | beta h => exact .beta h
  | pair h => exact .pair h
  | iota h a b c => exact .iota h a b c
  | piL _ _ ih => exact .under .pos0 ih
  | piR _ _ ih => exact .under .pos1 ih
  | lamL _ _ ih => exact .under .pos2 ih
  | lamR _ _ ih => exact .under .pos3 ih
  | appL _ _ ih => exact .under .pos4 ih
  | appR _ _ ih => exact .under .pos5 ih
  | sigmaL _ _ ih => exact .under .pos6 ih
  | sigmaR _ _ ih => exact .under .pos7 ih
  | packS _ _ ih => exact .under .pos8 ih
  | packL _ _ ih => exact .under .pos9 ih
  | packR _ _ ih => exact .under .pos10 ih
  | splitX _ _ ih => exact .under .pos11 ih
  | splitM _ _ ih => exact .under .pos12 ih
  | splitT _ _ ih => exact .under .pos13 ih
  | fam _ _ ih => exact .under .pos14 ih
  | intro _ _ ih => exact .under .pos15 ih
  | elimM _ _ ih => exact .under .pos16 ih
  | elimB _ _ ih => exact .under .pos17 ih
  | elimX _ _ ih => exact .under .pos18 ih

theorem three : Compute e = Red ↔ ∀ i, e i := by
  have eq : Compute e = Derive (switches e) := by
    funext a b; exact propext ⟨unfoldSlots,foldSlots⟩
  rw [eq,Rules.minimal]
  constructor
  · intro h i
    cases i with
    | beta => exact h .beta
    | pair => exact h .pair
    | iota => exact h .iota
  · intro h r
    cases r <;> simp [switches,h]

abbrev Step := Compute (fun _ => True)
theorem step_eq : Step = Red := three.mpr fun _ => trivial

def Common (t u : Expr) := ∃ v, StepsOf Step t v ∧ StepsOf Step u v
def Result (t n : Expr) := StepsOf Step t n ∧ Stops Step n

theorem common : Common x y ↔ Join x y := by
  simp only [Common,step_eq,reds_iff_star,Join]

theorem result : Result x y ↔ Normalizes x y := by
  unfold Result
  simp only [step_eq,reds_iff_star]
  rfl
end Yuta.Foundation
