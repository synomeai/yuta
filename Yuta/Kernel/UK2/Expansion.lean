import Yuta.Kernel.UK2.Check
namespace UK2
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

/-- No redex occurs anywhere. Expanded terms also exclude global names. -/
@[specialize allowGlobals] def normal (allowGlobals : Bool) : Expr → Bool
  | .global _ => allowGlobals
  | .var _ | .univ _ => true
  | .pi _ _ a b | .lam _ _ a b | .sigma _ _ a b => normal allowGlobals a && normal allowGlobals b
  | .app f x => (step (.app f x)).isNone && normal allowGlobals f && normal allowGlobals x
  | .pack a x y => normal allowGlobals a && normal allowGlobals x && normal allowGlobals y
  | .split x m t => (step (.split x m t)).isNone && normal allowGlobals x && normal allowGlobals m && normal allowGlobals t
  | .intro _ _ xs | .fam _ xs => (xs.map (normal allowGlobals)).all id
  | .elim k p m bs x =>
    (step (.elim k p m bs x)).isNone && normal allowGlobals m && (bs.map (normal allowGlobals)).all id && normal allowGlobals x

/-- Check the fields and branches without building a list of booleans. -/
@[specialize allowGlobals] def normalAll (allowGlobals : Bool) : Expr → Bool
  | .global _ => allowGlobals
  | .var _ | .univ _ => true
  | .pi _ _ a b | .lam _ _ a b | .sigma _ _ a b => normalAll allowGlobals a && normalAll allowGlobals b
  | .app f x => (step (.app f x)).isNone && normalAll allowGlobals f && normalAll allowGlobals x
  | .pack a x y => normalAll allowGlobals a && normalAll allowGlobals x && normalAll allowGlobals y
  | .split x m t => (step (.split x m t)).isNone && normalAll allowGlobals x && normalAll allowGlobals m && normalAll allowGlobals t
  | .intro _ _ xs | .fam _ xs => xs.all (normalAll allowGlobals)
  | .elim k p m bs x =>
    (step (.elim k p m bs x)).isNone && normalAll allowGlobals m && bs.all (normalAll allowGlobals) && normalAll allowGlobals x

@[csimp] theorem normalAll_eq : @normal = @normalAll := by
  funext g t
  induction t using Expr.rec
    (motive_2 := fun xs => (xs.map (normal g)).all id = xs.all (normalAll g)) <;>
    first | rfl | simp_all only [normal, normalAll, List.map_cons, List.all_cons, id_eq]

theorem headStable {allowGlobals} (t : Expr) (h : normal allowGlobals t = true) : step t = none := by
  cases t <;> try rfl
  all_goals simp [normal] at h
  all_goals first | exact h.1.1.1 | exact h.1.1

-- The same declaration prefix expands both the source and its type.
def definitions (d : Env) : List (String × Expr) :=
  d.globals.reverse.foldl (fun defs e => match e.source with
    | .definition body => (e.name,expand defs body)::defs
    | _ => defs) []

def expanded (d : Env) (t : Expr) := expand (definitions d) t

end UK2
