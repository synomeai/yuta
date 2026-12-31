import Yuta.Kernel.Environment
namespace Yuta.Term
open Expr

-- Only closed definitions already expanded against their declaration prefix
-- are substituted. Local indices are therefore unchanged under binders.
def expand (defs : List (String × Expr)) : Expr → Expr
  | .global s => (defs.lookup s).getD (.global s)
  | .pi k b a t => .pi k b (expand defs a) (expand defs t)
  | .lam k b a t => .lam k b (expand defs a) (expand defs t)
  | .app f x => .app (expand defs f) (expand defs x)
  | .sigma b c a t => .sigma b c (expand defs a) (expand defs t)
  | .pack s x y => .pack (expand defs s) (expand defs x) (expand defs y)
  | .split x m t => .split (expand defs x) (expand defs m) (expand defs t)
  | .fam id xs => .fam id (xs.map (expand defs))
  | .intro id j xs => .intro id j (xs.map (expand defs))
  | .elim id bits m bs x =>
    .elim id bits (expand defs m) (bs.map (expand defs)) (expand defs x)
  | t => t

def normal : Expr → Bool
  | .global _ => false
  | .var _ | .univ _ => true
  | .pi _ _ a b | .lam _ _ a b | .sigma _ _ a b => normal a && normal b
  | .app f x => (step (.app f x)).isNone && normal f && normal x
  | .pack a x y => normal a && normal x && normal y
  | .split x m t => (step (.split x m t)).isNone && normal x && normal m && normal t
  | .intro _ _ xs | .fam _ xs => (xs.map normal).all id
  | .elim k p m bs x =>
    (step (.elim k p m bs x)).isNone && normal m && (bs.map normal).all id && normal x

theorem headStable (t : Expr) (h : normal t = true) : step t = none := by
  cases t <;> try rfl
  all_goals simp [normal] at h
  all_goals first | exact h.1.1.1 | exact h.1.1

-- The same declaration prefix expands both the source and its type.
def definitions (d : Env) : List (String × Expr) :=
  d.globals.reverse.foldl (fun defs e => match e.source with
    | .definition body => (e.name,expand defs body)::defs
    | _ => defs) []

def expanded (d : Env) (t : Expr) := expand (definitions d) t

end Yuta.Term
