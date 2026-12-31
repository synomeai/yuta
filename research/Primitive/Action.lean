import Yuta.Kernel.SubstitutionAction

namespace Yuta.Primitive
open Yuta.Term Yuta.Metatheory

/-- The binding arity of each argument determines how to descend.
Only weakening is needed to extend an assignment under a binder. -/
def layer (f : Yuta.Metatheory.Sub → Expr → Expr) (s : Yuta.Metatheory.Sub) : Expr → Expr
  | .var i => s i
  | .univ l => .univ l
  | .global n => .global n
  | .lam k b a t => .lam k b (f s a) (f (up s) t)
  | .pi k b a t => .pi k b (f s a) (f (up s) t)
  | .sigma b c a t => .sigma b c (f s a) (f (up s) t)
  | .app x y => .app (f s x) (f s y)
  | .pack a x y => .pack (f s a) (f s x) (f s y)
  | .split x m t => .split (f s x) (f (up s) m) (f (up (up s)) t)
  | .fam n xs => .fam n (xs.map (f s))
  | .intro n j xs => .intro n j (xs.map (f s))
  | .elim n p m bs x => .elim n p (f s m) (bs.map (f s)) (f s x)

theorem fixed (s : Yuta.Metatheory.Sub) (t : Expr) : run s t = layer run s t := by
  cases t <;> simp [layer]

theorem forced (f : Yuta.Metatheory.Sub → Expr → Expr)
    (law : ∀ s t, f s t = layer f s t) : f = run := by
  funext s t
  induction t using Expr.rec
    (motive_2 := fun xs => ∀ s, xs.map (f s) = xs.map (run s)) generalizing s with
  | nil => rfl
  | cons _ _ a b => simp only [List.map_cons,a,b]
  | _ => rw [law,fixed]; clear law; simp only [layer, *]

/-- The identity and composition laws alone leave the action unspecified. -/
def inert (_ : Yuta.Metatheory.Sub) (t : Expr) := t

theorem loose :
    inert Expr.var = id ∧
    (∀ s r t, inert s (inert r t) = inert (inert s ∘ r) t) ∧ inert ≠ run := by
  refine ⟨rfl,fun _ _ _ => rfl,?_⟩
  intro e
  have p := congrFun (congrFun e (fun _ => Expr.univ 0)) (.var 0)
  rw [runVar] at p
  cases p

/-- A stronger countermodel fixes variables, but treats applications as opaque. -/
def opaqueApp (s : Yuta.Metatheory.Sub) (t : Expr) := match t with
  | .var i => s i
  | x => x

theorem looseVar :
    (∀ s i, opaqueApp s (.var i) = s i) ∧
    (∀ t, opaqueApp Expr.var t = t) ∧
    (∀ s r t, opaqueApp s (opaqueApp r t) = opaqueApp (opaqueApp s ∘ r) t) ∧
    opaqueApp ≠ run := by
  refine ⟨fun _ _ => rfl,fun t => by cases t <;> rfl,fun s r t => by cases t <;> rfl,?_⟩
  intro e
  have p := congrFun (congrFun e (fun _ => Expr.univ 0)) (.app (.var 0) (.var 0))
  simp [opaqueApp] at p
end Yuta.Primitive
