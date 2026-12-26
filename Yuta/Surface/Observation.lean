import Yuta.Surface.Kernel
import Yuta.Surface.Machine

/-! Equality of the two observable results is evidence carried by a successful
execution. It includes the family, tag and the order of every visible child. -/
namespace Surface
open UK2 UK25

namespace Observation
mutual
def same : View → View → Bool
  | .node a i xs,.node b j ys => a == b && i == j && allSame xs ys
  | .pair xs,.pair ys => allSame xs ys
  | _,_ => false
def allSame : List View → List View → Bool
  | [],[] => true
  | x::xs,y::ys => same x y && allSame xs ys
  | _,_ => false
end

mutual
theorem same_iff (x y : View) : same x y = true ↔ x = y := by
  cases x <;> cases y <;> simp only [same,allSame_iff,Bool.and_eq_true,beq_iff_eq,
    View.node.injEq,View.pair.injEq,and_assoc] <;> simp
theorem allSame_iff (xs ys : List View) : allSame xs ys = true ↔ xs = ys := by
  cases xs <;> cases ys <;> simp only [allSame,same_iff,allSame_iff,Bool.and_eq_true,
    List.cons.injEq] <;> simp
end
end Observation

/-- Running the closed term `t` gives `r`: the kernel computes `r`, and what the
machine shows is what is visible of `r`. The term need not be accepted for this
to have a meaning. What follows when it is, is in `Surface.Witness`. -/
def Kernel.Observed (d : Kernel) (t r : Expr) : Prop :=
  d.answer t = .ok r ∧ ∃ v b,
    d.load t = .ok v ∧ Machine.view d.families v = .ok b ∧ payload d.families limit r = .ok b

/-- Run a closed term both ways and compare. -/
def Kernel.observe (d : Kernel) (t : Expr) : E {r // d.Observed t r} :=
  match loaded : d.load t with
  | .error e => .error e
  | .ok v => match shown : Machine.view d.families v with
    | .error e => .error e
    | .ok a => match answered : d.answer t with
      | .error e => .error e
      | .ok r => match projected : payload d.families limit r with
        | .error e => .error e
        | .ok b =>
          if h : Observation.same a b then
            .ok ⟨r,answered,v,b,loaded,shown.trans (congrArg Except.ok ((Observation.same_iff ..).mp h)),projected⟩
          else .error "the machine and the kernel disagree"

theorem Kernel.observe_iff (d : Kernel) (t r : Expr) :
    (∃ b, d.observe t = .ok b ∧ b.val = r) ↔ d.Observed t r := by
  constructor
  · rintro ⟨b,_,rfl⟩
    exact b.property
  · rintro ⟨answered,v,b,loaded,shown,projected⟩
    unfold observe
    split
    · rename_i e; simp [loaded] at e
    · rename_i w e
      cases Except.ok.inj (loaded.symm.trans e)
      split
      · rename_i e; simp [shown] at e
      · rename_i a e
        cases Except.ok.inj (shown.symm.trans e)
        split
        · rename_i e; simp [answered] at e
        · rename_i q e
          cases Except.ok.inj (answered.symm.trans e)
          split
          · rename_i e; simp [projected] at e
          · rename_i y e
            cases Except.ok.inj (projected.symm.trans e)
            split
            · exact ⟨_,rfl,rfl⟩
            · rename_i bad; exact False.elim (bad ((Observation.same_iff ..).mpr rfl))

end Surface
