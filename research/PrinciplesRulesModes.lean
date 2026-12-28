import research.PrinciplesDeriveLimits
namespace Yuta.Foundation.Modes
open YutaUsage
open Yuta.Four (frame1 probe recoverMode)

inductive Ask where
  | budget (amount : D)
  | marked

def ask (m : Mode) : Ask → Bool
  | .budget d => decide (Fits m d)
  | .marked => OneContext.marks (frame1 m) 0

abbrev Bit2 := Bool × Bool

private theorem pigeon (a b c d e : Bit2) :
    a = b ∨ a = c ∨ a = d ∨ a = e ∨ b = c ∨ b = d ∨ b = e ∨
    c = d ∨ c = e ∨ d = e := by
  have enum (x : Bit2) : x = (true,true) ∨ x = (true,false) ∨ x = (false,true) ∨ x = (false,false) := by
    rcases x with ⟨_|_,_|_⟩ <;> decide
  have ha := enum a
  have hb := enum b
  have hc := enum c
  have hd := enum d
  have he := enum e
  grind only

abbrev MarkFree (m : Mode) := ask m .marked = false

theorem lowerTwo (f : Mode → Bit2) :
    ∃ x y, MarkFree x ∧ MarkFree y ∧ f x = f y ∧ x ≠ y := by
  have h := pigeon (f .index) (f (.pass .linear)) (f (.pass .erased))
    (f (.pass .reuse)) (f (.pass .ghostReuse))
  rcases h with p|p|p|p|p|p|p|p|p|p <;> exact ⟨_,_,by decide,by decide,p,by decide⟩

def fixed (a b c : Ask) (m : Mode) := (ask m a, ask m b, ask m c)

theorem lowerThree (a b c : Ask) : ¬ Function.Injective (fixed a b c) := by
  intro inj
  cases a with
  | marked =>
    obtain ⟨x,y,l,r,h,n⟩ := lowerTwo fun m => (ask m b,ask m c)
    exact n (inj (Prod.ext (l.trans r.symm) h))
  | budget u =>
    cases b with
    | marked =>
      obtain ⟨x,y,l,r,h,n⟩ := lowerTwo fun m => (ask m (.budget u),ask m c)
      exact n (inj (Prod.ext ((Prod.mk.inj h).1)
        (Prod.ext (l.trans r.symm) ((Prod.mk.inj h).2))))
    | budget v =>
      cases c with
      | marked =>
        obtain ⟨x,y,l,r,h,n⟩ := lowerTwo fun m => (ask m (.budget u),ask m (.budget v))
        exact n (inj (Prod.ext ((Prod.mk.inj h).1)
          (Prod.ext ((Prod.mk.inj h).2) (l.trans r.symm))))
      | budget w =>
        have same (d : D) : ask .index (.budget d) = ask .copied (.budget d) := by
          simp only [ask,decide_eq_decide]
          exact (Yuta.Four.budgetAlone.1 d)
        have e := inj (show fixed (.budget u) (.budget v) (.budget w) .index =
            fixed (.budget u) (.budget v) (.budget w) .copied from
            Prod.ext (same u) (Prod.ext (same v) (same w)))
        cases e

theorem upperFour : Function.Injective probe := fun {_ _} e => (recoverMode _ _).mp e

/-- The last question is chosen from the first two answers. -/
def adaptive (m : Mode) :=
  let free := ask m (.budget 0)
  let ghost := ask m (.budget (Mode.pass .erased).weight)
  (free,ghost,ask m (if free && !ghost then .marked else .budget 1))

theorem upperThree : Function.Injective adaptive := by
  intro x y
  cases x <;> cases y <;> first | decide | skip
  all_goals repeat' first | rename_i a; cases a
  all_goals decide

end Yuta.Foundation.Modes
