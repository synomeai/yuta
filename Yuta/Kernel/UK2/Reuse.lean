import Yuta.Kernel.UK2.Syntax

/-! A missing result means that the caller can keep the original subtree. -/
namespace UK2.Reuse
variable {α β γ δ : Type}

@[inline] def one (g : α → β) (x : α) (a : Option α) : Option β :=
  if a.isNone then none else some (g (a.getD x))

@[inline] def two (g : α → β → γ) (x : α) (y : β)
    (a : Option α) (b : Option β) : Option γ :=
  if a.isNone && b.isNone then none else some (g (a.getD x) (b.getD y))

@[inline] def three (g : α → β → γ → δ) (x : α) (y : β) (z : γ)
    (a : Option α) (b : Option β) (c : Option γ) : Option δ :=
  if a.isNone && b.isNone && c.isNone then none
  else some (g (a.getD x) (b.getD y) (c.getD z))

variable (f : Nat → Nat → Expr)

@[inline] def index (d i : Nat) : Option Expr :=
  if i < d then none else
    let u := f d (i-d)
    match u with
    | .var j => if i == j then none else some u
    | _ => some u

mutual
def visit (d : Nat) : @& Expr → Option Expr
  | .univ _ | .global _ => none
  | .var i => index f d i
  | .pi k b a t => two (Expr.pi k b) a t (visit d a) (visit (d+1) t)
  | .lam k b a t => two (Expr.lam k b) a t (visit d a) (visit (d+1) t)
  | .sigma b c a t => two (Expr.sigma b c) a t (visit d a) (visit (d+1) t)
  | .app g x => two Expr.app g x (visit d g) (visit d x)
  | .pack s x y => three Expr.pack s x y (visit d s) (visit d x) (visit d y)
  | .split x m t => three Expr.split x m t (visit d x) (visit (d+1) m) (visit (d+2) t)
  | .fam k xs => one (Expr.fam k) xs (visitList d xs)
  | .intro k j xs => one (Expr.intro k j) xs (visitList d xs)
  | .elim k p m bs x => three (Expr.elim k p) m bs x (visit d m) (visitList d bs) (visit d x)
def visitList (d : Nat) : @& List Expr → Option (List Expr)
  | [] => none
  | x::xs => two List.cons x xs (visit d x) (visitList d xs)
end

private theorem one_eq (g : α → β) x a :
    (one g x a).getD (g x) = g (a.getD x) := by cases a <;> rfl

private theorem two_eq (g : α → β → γ) x y a b :
    (two g x y a b).getD (g x y) = g (a.getD x) (b.getD y) := by
  cases a <;> cases b <;> rfl

private theorem three_eq (g : α → β → γ → δ) x y z a b c :
    (three g x y z a b c).getD (g x y z) = g (a.getD x) (b.getD y) (c.getD z) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem visit_eq (d t) : (visit f d t).getD t = mapVars f d t := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ d,
      (visitList f d xs).getD xs = xs.map (mapVars f d)) generalizing d with
  | var i =>
    rw [visit,mapVars,index]
    split
    · rfl
    cases h : f d (i-d) <;> try rfl
    simp only
    split
    · rename_i e; rw [eq_of_beq e]; rfl
    · rfl
  | _ => simp only [visit,visitList,mapVars,List.map_nil,List.map_cons,
      one_eq,two_eq,three_eq, *] <;> rfl

end UK2.Reuse
