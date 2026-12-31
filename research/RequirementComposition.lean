import research.Information
import research.ResidualBudget
import research.AdmissionPreservation

namespace Yuta.Decision.Requirements
variable {X Y Z : Type}

-- Composition of relational successes alone can discard a failed path.
def successes (c : Context X Y) (d : Context Y Z) : Context X Z :=
  fun x o => ∃ y, c x (some y) ∧ d y o

def chain (c : Context X Y) (d : Context Y Z) : Context X Z :=
  fun x o => successes c d x o ∨
    (o = none ∧ (c x none ∨ ∃ y, c x (some y) ∧ ¬ ∃ r, d y r))

theorem chain_iff (c : Context X Y) (d : Context Y Z) (p : Z → Prop) (x : X) :
    Needs (chain c d) p x ↔ Needs c (Needs d p) x := by
  constructor
  · rintro ⟨⟨o,e⟩,h⟩
    have no : ¬ chain c d x none := h none
    refine ⟨?_,?_⟩
    · rcases e with ⟨y,f,_⟩|⟨rfl,k⟩
      · exact ⟨_,f⟩
      · exact (no (.inr ⟨rfl,k⟩)).elim
    · rintro (_|y) g
      · exact no (.inr ⟨rfl,.inl g⟩)
      · refine ⟨?_,fun r l => h r (.inl ⟨y,g,l⟩)⟩
        exact Classical.byContradiction (fun bad => no (.inr ⟨rfl,.inr ⟨y,g,bad⟩⟩))
  · rintro ⟨⟨_|y,e⟩,h⟩
    · exact False.elim (h none e)
    obtain ⟨⟨o,k⟩,_⟩ := show Needs d p y from h _ e
    refine ⟨⟨o,.inl ⟨y,e,k⟩⟩,?_⟩
    rintro r (⟨z,f,l⟩|⟨rfl,g|⟨z,f,bad⟩⟩)
    · exact (show Needs d p z from h _ f).2 r l
    · exact h none g
    · exact bad (show Needs d p z from h _ f).1

def choose : Context Unit Bool := fun _ o => o ≠ none
def stuck : Context Bool Unit := fun b o => b = true ∧ o = some ()

theorem lostPath :
    Needs (successes choose stuck) (fun _ => True) () ∧
    ¬ Needs choose (Needs stuck (fun _ => True)) () := by
  refine ⟨⟨⟨some (),true,by unfold choose; decide,rfl,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨_,_,_,rfl⟩; trivial
  · intro h
    obtain ⟨_,e,_⟩ := (show Needs stuck _ false from h.2 (some false) (by unfold choose; decide)).1
    contradiction

#print axioms chain_iff
#print axioms lostPath
end Yuta.Decision.Requirements

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory YutaUsage

def advance (b : Option Mode) (y : D) := b.bind (fun m => remaining m y)

theorem advance_iff (b : Option Mode) (y z : D) :
    FitsRest (advance b y) z ↔ FitsRest b (y + z) := by
  cases b with
  | none => exact Iff.rfl
  | some m => exact remaining_iff m y z

theorem staged (m : Mode) (x y z : D) :
    FitsRest (advance (remaining m x) y) z ↔ FitsRest (remaining m (x+y)) z := by
  rw [advance_iff,remaining_iff,remaining_iff,Rig.aa]

variable {d : Env} {g : Ctx} {as ts bs rs cs ss : List Expr}

def Prepared.join (p : Prepared d g as ts) (q : Prepared d g bs rs) :
    Prepared d g (as ++ bs) (ts ++ rs) :=
  ⟨p.built,_,p.proof.append q.proof⟩

theorem stagedBatch (p : Prepared d g as ts) (q : Prepared d g bs rs) :
    finishBatch (p.join q) cs ss = finishBatch p (bs ++ cs) (rs ++ ss) := by
  rw [finish_eq,finish_eq,List.append_assoc,List.append_assoc]

#print axioms staged
#print axioms stagedBatch
end Yuta.Decision.Total

namespace Yuta.Information
open Yuta.Decision.Requirements
variable {X M N Y : Type}
theorem residual (send : X → M) (c : Context X N) (d : Context N Y) (p : Y → Prop) :
    Keeps send (Needs (chain c d) p) ↔ Keeps send (Needs c (Needs d p)) := by
  rw [show Needs (chain c d) p = Needs c (Needs d p) from funext fun x => propext (chain_iff c d p x)]
end Yuta.Information
