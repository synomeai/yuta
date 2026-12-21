import K95.Environment
namespace Yuta.K95.Correlation
open K92 K92.Examples

-- A stable guard denotes a value, not two reads of a changing location.
def choose (c x y : T) := T.elim 0 false c B [y,x]
def duo := T.sigma .linear .linear B B
def term (a b : T) := T.pack duo
  (choose a (.v 0) (bit false)) (choose b (bit false) (.v 0))
def sameGuard := T.lam .once .reuse B (.lam .once .linear B (term (.v 1) (.v 1)))
def factored := T.lam .once .reuse B (.lam .once .linear B
  (.elim 0 false (.v 1) duo
    [.pack duo (bit false) (.v 0),.pack duo (.v 0) (bit false)]))

def count (a b : Bool) := a.toNat + (!b).toNat
theorem exact (a b : Bool) : count a b = 1 ↔ a = b := by
  cases a <;> cases b <;> decide

-- A pair names the guards for two complementary uses of a single token.
-- Distinct tokens may have independent guards. A local comparison stays
-- linear in the list size, while global enumeration explores 2^n assignments.
abbrev Guards := List (Nat × Nat)
def safe (gs : Guards) := ∀ ρ : Nat → Bool, ∀ g ∈ gs, count (ρ g.1) (ρ g.2) = 1
def localCheck (gs : Guards) := gs.all fun g => g.1 == g.2

theorem complete (gs : Guards) : localCheck gs = true ↔ safe gs := by
  simp only [localCheck,List.all_eq_true,beq_iff_eq,safe,exact]
  constructor
  · intro h ρ g hg; rw [h g hg]
  · intro h g hg
    have e := h (fun i => i == g.1) g hg
    exact (beq_iff_eq.mp (e.symm.trans (beq_self_eq_true _))).symm

def enumerate (n : Nat) (gs : Guards) :=
  (List.range (2^n)).all fun w =>
    gs.all fun g => count (w.testBit g.1) (w.testBit g.2) == 1

-- Distinguish call-by-name repetition, per-slot evaluation, and sharing.
-- This small trace model deliberately allows effects outside the pure kernel.
inductive Strategy | inlineTerm | strict | shared
def requests (s : Strategy) (uses : List Nat) : Nat :=
  match s with
  | .inlineTerm => uses.sum
  | .strict => uses.length
  | .shared => if uses.isEmpty then 0 else 1

-- One exclusive right can support exactly one acquisition.
def permitted (s : Strategy) (uses : List Nat) := requests s uses = 1
theorem mergingChangesRights :
    ¬ permitted .strict [1,1] ∧ permitted .shared [1,1] ∧
    permitted .inlineTerm [0,1] ∧ ¬ permitted .inlineTerm [2] := by
  unfold permitted requests; decide
end Yuta.K95.Correlation
