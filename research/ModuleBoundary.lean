import YutaLink.Component

namespace ModuleBoundary
open YutaCore YutaUsage

-- One imported ticket used by each of two exports looks correct in isolation.
-- The joint budget eliminates this alias. Both demands are mandatory.
private def lin := Mode.pass .linear
private def oneTicket := Ctx.bind .nil lin (.univ 0)
private def twoTickets := Ctx.bind oneTicket lin (.univ 0)

theorem single_ok : Safe oneTicket oneTicket (eye : Mat D 1 1) := by
  intro d h
  rwa [identity]

theorem duplicate_bad : ¬ Safe twoTickets oneTicket (fun _ _ => 1) := by
  intro h
  have b : Budget twoTickets (fun _ => 1) := by
    intro i c
    rcases (show i = 0 ∨ i = 1 from (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i) with rfl|rfl <;>
      rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> decide
  exact (by decide : ¬ Fits lin (1 + 1)) (h _ b 0)

-- A ghost identity can provide a ghost slot but not an executable one.
theorem no_promotion (A : Term 0) :
    ¬ Safe (.bind .nil (.pass .reuse) A) (.bind .nil (.pass .ghostReuse) A)
      (eye : Mat D 1 1) := by
  intro h
  have b : Budget (.bind .nil (.pass .reuse) A) (fun _ => 1) := by
    intro i
    rw [show i = 0 by omega]
    exact (by decide : Fits (.pass .reuse) 1)
  have hh := h _ b
  rw [identity] at hh
  exact (by decide : ¬ Fits (.pass .ghostReuse) 1) (hh 0)

end ModuleBoundary
