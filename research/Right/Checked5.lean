import research.Right.Argument4
import Yuta.Surface.Checked

namespace Right.Checked5
open Surface Surface.Reread UK2 UK3 OneContext.Moves
open Right.Kept3 Right.Argument4
open Right.Waiting3.Example (N ps nm z)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem unique : UniqueNames afterFn.env.globals := by
  intro e he g hg eq
  simp only [afterFn,Case.register,initial,Case.more,before,List.mem_cons,List.not_mem_nil,
    or_false] at he hg
  rcases he with rfl|rfl|rfl <;> rcases hg with rfl|rfl|rfl <;> first | rfl | contradiction

theorem noDerivation (a) : ¬ Judges afterFn.env [] callZ a := by
  intro app
  have fn : Judges afterFn.env [] (.global (waitName 0)) outerType :=
    registeredType (f := ⟨waitName 0,view,initial.toFrame,{},ps,bodyE,outerType⟩)
      scopedFn (.head _)
  have arg := (appliedAt unique fn app).1
  have zt : Judges afterFn.env [] z N :=
    .intro (f := n.shape) (row := ⟨[],[]⟩) rfl rfl .nil
  have clash := (uniqueByNames unique zt arg).unique (by simp [N,UK2.normal]) (by simp [void,UK2.normal])
  exact (by decide : ("N" : String) ≠ "E") (Expr.fam.inj clash).1

theorem excludesCall {Q a} : ¬ Checked s Q names afterFn callZ a :=
  fun j => noDerivation a j.deriv

theorem excludesLocal : ¬ CheckedState names localView afterFn :=
  fun m => noDerivation N (m.locals ("y",callZ,N) (.head _))

#print axioms noDerivation
#print axioms excludesCall
#print axioms excludesLocal
end Right.Checked5
