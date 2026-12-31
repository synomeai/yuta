import Yuta.Kernel.Inversion

/-! What the annotations hide.

The type in a pair, on a function and in a motive is never computed with. An
implementation has its own type there and the client the hidden one, so terms
are compared without them. -/
namespace Yuta.Admission.Many
open Yuta.Term Yuta.Metatheory Expr

def erase : Expr → Expr
  | .univ l => .univ l
  | .var i => .var i
  | .global k => .global k
  | .pi k b a t => .pi k b (erase a) (erase t)
  | .sigma b c a t => .sigma b c (erase a) (erase t)
  | .lam k b _ t => .lam k b (.univ 0) (erase t)
  | .app f x => .app (erase f) (erase x)
  | .pack _ x y => .pack (.univ 0) (erase x) (erase y)
  | .split x _ t => .split (erase x) (.univ 0) (erase t)
  | .fam k xs => .fam k (xs.map erase)
  | .intro k j xs => .intro k j (xs.map erase)
  | .elim k p _ bs x => .elim k p (.univ 0) (bs.map erase) (erase x)

theorem eraseRun (s : Sub) (t : Expr) : erase (run s t) = run (erase ∘ s) (erase t) := by
  have natural : ∀ (s r : Sub), (∀ n j, erase (lift n (s j)) = lift n (r j)) → ∀ t, erase (run s t) = run r (erase t) := by
    intro s r stable t
    suffices ∀ d, erase (mapVars (atDepth s) d t) = mapVars (atDepth r) d (erase t) from this 0
    induction t using Expr.rec
      (motive_2 := fun xs => ∀ d, (xs.map (mapVars (atDepth s) d)).map erase = (xs.map erase).map (mapVars (atDepth r) d)) with
    | var => intro d; simp only [mapVars,erase]; split <;> simp [erase,atDepth,stable]
    | _ => intros; simp only [mapVars,erase,List.map_nil,List.map_cons, *]
  have shift : ∀ n t, erase (lift n t) = lift n (erase t) := by
    intro n t
    rw [← runShift]
    exact natural _ _ (fun n j => by simp [lift,mapVars,erase]) t
  exact natural _ _ (fun n j => shift n (s j)) t

theorem eraseLift (n t) : erase (lift n t) = lift n (erase t) := by
  rw [← runShift,eraseRun]
  have e : (erase ∘ fun i => .var (i+n)) = fun i => .var (i+n) := by funext i; simp [erase]
  rw [e,runShift]

theorem eraseSub (xs t) : erase (Yuta.Term.subst xs t) = Yuta.Term.subst (xs.map erase) (erase t) := by
  rw [← runPlug,← runPlug,eraseRun]
  congr 1
  funext i
  simp only [Function.comp_apply,plug,List.getElem?_map,List.length_map]
  cases xs[i]? <;> simp [erase]

theorem eraseApps (t : Expr) (xs : List Expr) : erase (apps t xs) = apps (erase t) (xs.map erase) := by
  induction xs generalizing t <;> simp_all [apps,erase]

theorem eraseInputs (key p m bs xs bits) :
    (inputs key p m bs xs bits).map erase = inputs key p (.univ 0) (bs.map erase) (xs.map erase) bits := by
  induction xs generalizing bits with
  | nil => simp [inputs]
  | cons x xs ih =>
    cases bits with
    | nil => simp [inputs]
    | cons bit bits => unfold inputs at *; cases bit <;> simp [ih,erase]

/-- Computation does not depend on the annotations. -/
theorem erasePar {t u} (p : Par t u) : Par (erase t) (erase u) := by
  induction p using Par.rec (motive_2 := fun xs ys _ => Pars (xs.map erase) (ys.map erase)) with
  | nil => exact .nil
  | cons _ _ a b => exact .cons a b
  | beta _ _ a b => simp only [eraseSub,List.map_cons,List.map_nil,erase]; exact .beta a b
  | pair _ _ _ a b c => simp only [eraseSub,List.map_cons,List.map_nil,erase]; exact .pair a b c
  | iota _ _ _ arm bits len a b c =>
    simp only [erase,eraseApps,eraseInputs]
    exact .iota (.same _) b c (by simp [arm]) bits (by simpa using len)
  | _ => simp only [erase]; constructor <;> first | assumption | exact .same _

theorem eraseJoin {t u} (p : Join t u) : Join (erase t) (erase u) := p.map _ erasePar
end Yuta.Admission.Many
