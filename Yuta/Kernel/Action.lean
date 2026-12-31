import Yuta.Kernel.Sparse

/-! The executable representation stays sparse. A bill acts on an arbitrary
incoming count at each name. Equality of effects tests both usage channels. -/
open Yuta.Decision.Total (Via)
namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory
open YutaUsage (Grant Rig)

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
def times (a : Action) (w : Count) := draw (Yuta.Metatheory.times w a.den)
theorem denAdd (a b : Action) : (a.add b).den = plus a.den b.den := by
  funext i
  exact (b.shift i (a.run i 0)).trans (Rig.ac _ _)
theorem denTail (a : Action) : a.tail.den = Yuta.Metatheory.tail a.den := rfl
theorem denTimes (w) (a : Action) : (a.times w).den = Yuta.Metatheory.times w a.den := drawDen _
theorem denOne (i) : (one i).den = delta i := drawDen _
theorem denNone : none.den = zero := drawDen _
theorem commute (a b : Action) (i n) : (a.add b).run i n = (b.add a).run i n := by
  rw [(a.add b).shift,(b.add a).shift]
  change (a.add b).den i + n = (b.add a).den i + n
  rw [denAdd,denAdd]
  exact congrArg (· + n) (Rig.ac _ _)
end Action

def armUses (ps : List (List Grant × Action)) : Bills := ps.map fun p => (p.1,p.2.den)
def chargeArms (ps : List (List Grant × Action)) := Action.draw (spent (armUses ps))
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

/-- Equality and decompositions of actions reduce to the original usage
equations, for every incoming count in both channels. -/
theorem Action.draw_eq {u : Uses} {a : Action} : draw u = a ↔ u = a.den :=
  ⟨fun h => by rw [← h,drawDen], fun h => (congrArg draw h).trans a.restore⟩

theorem Action.split_iff {u : Uses} {a b : Action} :
    draw u = a.add b ↔ u = plus a.den b.den := by
  rw [draw_eq,denAdd]

end Actions

namespace Sparse
open Actions

/-- An immutable view of a bill. No traversal or second vector is needed. -/
@[inline] def action (s : Sparse) := Action.draw s.den

theorem action_iff {s t : Sparse} : s.action = t.action ↔ s.den = t.den :=
  by rw [action,action,Action.draw_eq,Action.drawDen]

/-- Any representation theorem for a sparse result lifts to the effect
on every initial ledger. This includes sums, scaling and branch bills. -/
theorem action_eq {s : Sparse} {a : Actions.Action} : s.action = a ↔ s.den = a.den :=
  Action.draw_eq

end Sparse

/-- The checked rule determines the entire action, including failure. -/
theorem _root_.Yuta.Decision.Total.Via.action_iff {β : Type} {den : β → Uses} {p : Yuta.Decision.Total.Rule Uses}
    (v : Via den p) (a : Actions.Action) :
    v.run.map (Actions.Action.draw ∘ den) = some a ↔ p a.den := by
  rw [← v.iff_run,← Option.map_map]
  cases v.run.map den <;> simp [Actions.Action.draw_eq]
end Yuta.Admission
