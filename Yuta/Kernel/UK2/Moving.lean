import Yuta.Kernel.UK3.SigMap
import Yuta.Kernel.UK2.Reuse

/-! A signature map which only renames constants and families. -/
namespace UK2.Reuse.Names
variable {α β γ δ : Type} (g h : String → String)

@[inline] def changeName (f : String → String) (k : String) : Option String :=
  let j := f k
  if j == k then none else some j

mutual
def visit : @& Expr → Option Expr
  | .univ _ | .var _ => none
  | .global k => one Expr.global k (changeName g k)
  | .pi k b a t => two (Expr.pi k b) a t (visit a) (visit t)
  | .lam k b a t => two (Expr.lam k b) a t (visit a) (visit t)
  | .sigma b c a t => two (Expr.sigma b c) a t (visit a) (visit t)
  | .app f x => two Expr.app f x (visit f) (visit x)
  | .pack s x y => three Expr.pack s x y (visit s) (visit x) (visit y)
  | .split x m t => three Expr.split x m t (visit x) (visit m) (visit t)
  | .fam k xs => two Expr.fam k xs (changeName h k) (visitList xs)
  | .intro k j xs => two (fun l => Expr.intro l j) k xs (changeName h k) (visitList xs)
  | .elim k p m bs x =>
    let a := visit m
    let b := visitList bs
    let c := visit x
    match changeName h k with
    | none => three (Expr.elim k p) m bs x a b c
    | some l => some (.elim l p (a.getD m) (b.getD bs) (c.getD x))
def visitList : @& List Expr → Option (List Expr)
  | [] => none
  | x::xs => two List.cons x xs (visit x) (visitList xs)
end

private theorem one_eq (g : α → β) x a :
    (one g x a).getD (g x) = g (a.getD x) := by cases a <;> rfl

private theorem two_eq (g : α → β → γ) x y a b :
    (two g x y a b).getD (g x y) = g (a.getD x) (b.getD y) := by
  cases a <;> cases b <;> rfl

private theorem three_eq (g : α → β → γ → δ) x y z a b c :
    (three g x y z a b c).getD (g x y z) = g (a.getD x) (b.getD y) (c.getD z) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem name_eq (f k) : (changeName f k).getD k = f k := by
  unfold changeName
  dsimp
  split
  · rename_i e; exact (eq_of_beq e).symm
  · rfl

def action : UK3.SigMap := ⟨h,fun k => .global (g k)⟩

theorem visit_eq (t) : (visit g h t).getD t = (action g h).act t := by
  induction t using Expr.rec (motive_2 := fun xs =>
      (visitList g h xs).getD xs = xs.map (action g h).act) with
  | elim k p m bs x a b c =>
    have e := name_eq h k
    rw [visit,UK3.SigMap.act,← a,← b,← c]
    cases r : changeName h k <;> rw [r] at e <;>
      simp only [Option.getD_none,Option.getD_some] at e <;> simp only [action, ← e, three_eq,Option.getD_some]
  | _ => simp only [visit,visitList,UK3.SigMap.act,List.map_nil,List.map_cons,
      one_eq,two_eq,three_eq,name_eq, *] <;> rfl

end UK2.Reuse.Names
