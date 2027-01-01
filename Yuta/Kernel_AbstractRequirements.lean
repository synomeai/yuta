import Yuta.Kernel_EliminationPreservation
namespace Yuta.Decision.External
open Yuta.Term Yuta.Metatheory
abbrev Names := List (String × String)
abbrev Table := List (String × Expr)

-- Insert slots before the old locals, never before the bound variables.
def walk (f : Names) (n : Nat) (atName : Nat → String → Expr) (d : Nat) : Expr → Expr
  | .univ l => .univ l
  | .var i => .var (if i < d then i else i+n)
  | .global k => atName d k
  | .pi k b a t => .pi k b (walk f n atName d a) (walk f n atName (d+1) t)
  | .lam k b a t => .lam k b (walk f n atName d a) (walk f n atName (d+1) t)
  | .app g x => .app (walk f n atName d g) (walk f n atName d x)
  | .sigma b c a t => .sigma b c (walk f n atName d a) (walk f n atName (d+1) t)
  | .pack a x y => .pack (walk f n atName d a) (walk f n atName d x) (walk f n atName d y)
  | .split x m t => .split (walk f n atName d x) (walk f n atName (d+1) m) (walk f n atName (d+2) t)
  | .fam k xs => .fam ((f.lookup k).getD k) (xs.map (walk f n atName d))
  | .intro k j xs => .intro ((f.lookup k).getD k) j (xs.map (walk f n atName d))
  | .elim k r m bs x => .elim ((f.lookup k).getD k) r (walk f n atName d m)
      (bs.map (walk f n atName d)) (walk f n atName d x)

def slot (k : String) : Table → Option Nat
  | [] => none
  | (j,_)::xs => if k == j then some 0 else (slot k xs).map Nat.succ

def expose (xs : Table) (d : Nat) (k : String) : Expr :=
  match slot k xs with
  | none => .global k
  | some i => .var (i+d)

def resolve (xs : Table) (d : Nat) (k : String) :=
  lift d ((xs.lookup k).getD (.global k))

theorem lookup (xs : Table) (k : String) :
    match slot k xs with
    | none => xs.lookup k = none
    | some i => (xs.map Prod.snd)[i]? = xs.lookup k ∧ i < xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,t⟩ := x
    by_cases h : k = j
    · subst j; simp [slot,List.lookup]
    · have ne : (k == j) = false := by simp [h]
      cases e : slot k xs <;> rw [e] at ih
      · simpa only [slot,ne,Bool.false_eq_true,ite_false,e,Option.map_none,List.lookup] using ih
      · simp only [slot,ne,Bool.false_eq_true,ite_false,e,Option.map_some,List.lookup,
          List.map_cons,List.getElem?_cons_succ,List.length_cons,Nat.succ_lt_succ_iff]
        exact ih

theorem name (xs : Table) (d : Nat) (k : String) :
    mapVars (atDepth (plug (xs.map Prod.snd))) d (expose xs d k) = resolve xs d k := by
  have h := lookup xs k
  unfold expose resolve
  cases e : slot k xs <;> rw [e] at h
  · simp [h,mapVars,lift]
  · rename_i i
    obtain ⟨a,b⟩ := h
    have hv := a.symm.trans (List.getElem?_eq_getElem (by simpa using b : i < (xs.map Prod.snd).length))
    simp [mapVars,atDepth,plug,a,hv,show ¬ i+d < d by omega]

theorem bridge (xs : Table) (f : Names) (d : Nat) (t : Expr) :
    mapVars (atDepth (plug (xs.map Prod.snd))) d (walk f xs.length (expose xs) d t) =
      walk f 0 (resolve xs) d t := by
  induction t using Expr.rec
    (motive_2 := fun ts => ∀ d, (ts.map (walk f xs.length (expose xs) d)).map
      (mapVars (atDepth (plug (xs.map Prod.snd))) d) = ts.map (walk f 0 (resolve xs) d))
    generalizing d with
  | var i =>
    by_cases h : i < d
    · simp [walk,mapVars,h]
    · have e : (xs.map Prod.snd)[i+xs.length-d]? = none :=
        List.getElem?_eq_none (by simp; omega)
      simp [walk,mapVars,h,show ¬ i+xs.length < d by omega,atDepth,plug,e,lift]
      <;> omega
  | _ => simp_all only [walk,mapVars,name,List.map_nil,List.map_cons]

theorem applySlots (xs : Table) (f : Names) (t : Expr) :
    run (plug (xs.map Prod.snd)) (walk f xs.length (expose xs) 0 t) =
      walk f 0 (resolve xs) 0 t := bridge xs f 0 t

#print axioms applySlots
end Yuta.Decision.External

namespace Yuta.Decision.External
open Yuta.Term Yuta.Metatheory
-- Under a split two outer variables move past both new binders.
example :
    run (plug [.var 0]) (walk [] 1 (expose [("x",.var 0)]) 0
      (.split (.var 0) (.global "x") (.app (.global "x") (.var 2)))) =
    .split (.var 0) (.var 1) (.app (.var 2) (.var 2)) := by
  simp [run,walk,expose,slot,mapVars,atDepth,plug,lift]
end Yuta.Decision.External
