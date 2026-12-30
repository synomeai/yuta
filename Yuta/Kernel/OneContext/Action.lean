import Yuta.Kernel.OneContext.Sparse

/-! The executable representation stays sparse. A bill acts on an arbitrary
incoming count at each name. Equality of effects tests both usage channels. -/
namespace OneContext
open UK2 UK3
open YutaUsage (Mode Rig)

namespace Actions
/-- State at one name records demand already consumed in both channels.
Saturation preserves errors: a second linear draw is not silently dropped. -/
structure Action where
  run : Nat → Count → Count
  shift : ∀ i n, run i n = run i 0 + n

namespace Action
def den (a : Action) : Uses := fun i => a.run i 0
def draw (x : Uses) : Action :=
  ⟨fun i n => x i + n,fun i _ => by rw [plusNone]⟩
theorem drawDen (u) : (draw u).den = u := funext fun i => plusNone (u i)
def none := draw zero
def one (i : Nat) := draw (delta i)
def add (a b : Action) : Action :=
  ⟨fun i n => b.run i (a.run i n),fun i n => by
    rw [b.shift i (a.run i n),a.shift i n,b.shift i (a.run i 0),Rig.aa]⟩
def tail (a : Action) : Action :=
  ⟨fun i => a.run (i+1),fun i => a.shift (i+1)⟩
def times (a : Action) (w : Count) := draw (UK3.times w a.den)
theorem denAdd (a b : Action) : (a.add b).den = plus a.den b.den := by
  funext i
  exact (b.shift i (a.run i 0)).trans (Rig.ac _ _)
theorem denTail (a : Action) : a.tail.den = UK3.tail a.den := rfl
theorem denTimes (w) (a : Action) : (a.times w).den = UK3.times w a.den := drawDen _
theorem denOne (i) : (one i).den = delta i := drawDen _
theorem denNone : none.den = zero := drawDen _
theorem commute (a b : Action) (i n) : (a.add b).run i n = (b.add a).run i n := by
  rw [(a.add b).shift,(b.add a).shift]
  change (a.add b).den i + n = (b.add a).den i + n
  rw [denAdd,denAdd]
  exact congrArg (· + n) (Rig.ac _ _)
end Action

def armUses (ps : List (List Mode × Action)) : Bills := ps.map fun p => (p.1,p.2.den)
def chargeArms (ps : List (List Mode × Action)) := Action.draw (spent (armUses ps))
theorem denArms (ps) : (chargeArms ps).den = spent (armUses ps) := Action.drawDen _

theorem Action.restore (a : Action) : draw a.den = a := by
  cases a with
  | mk run h =>
    unfold draw den
    congr
    funext i n
    exact (h i n).symm

theorem Action.ext {a b : Action} (e : a.den = b.den) : a = b :=
  a.restore.symm.trans ((congrArg Action.draw e).trans b.restore)

end Actions

namespace Sparse
open Actions

/-- An immutable view of a bill. No traversal or second vector is needed. -/
@[inline] def action (s : Sparse) := Action.draw s.den

theorem action_iff {s t : Sparse} : s.action = t.action ↔ s.den = t.den := by
  refine ⟨fun h => ?_,congrArg Action.draw⟩
  simpa only [action,Action.drawDen] using congrArg Action.den h

theorem actionNone : Sparse.none.action = Action.none := rfl
theorem actionOne (i : Nat) : (one i).action = Action.one i :=
  congrArg Action.draw (denOne i)

theorem actionAdd (s t : Sparse) : (s.add t).action = s.action.add t.action := by
  apply Action.ext
  rw [Action.denAdd,action,action,action,Action.drawDen,Action.drawDen,Action.drawDen,denAdd]

theorem actionTail (s : Sparse) : s.tail.action = s.action.tail := by
  apply Action.ext
  rw [Action.denTail,action,action,Action.drawDen,Action.drawDen,denTail]

theorem actionTimes (w : Count) (s : Sparse) : (s.times w).action = s.action.times w := by
  simp only [action,denTimes,Action.times,Action.drawDen]

theorem actionArms (ps : Plans) :
    (spentOf ps).action = chargeArms (ps.map fun p => (p.1,p.2.action)) := by
  simp only [action,denSpent,chargeArms,armUses,denPlans,List.map_map,Function.comp_def,Action.drawDen]

end Sparse
end OneContext
