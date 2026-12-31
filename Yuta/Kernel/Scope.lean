import Yuta.Kernel.Iota
import Yuta.Kernel.Environment
namespace Yuta.Metatheory
open Yuta.Term Expr

theorem scopedAt {n t} (h : fixedAt n t = true) : Scoped n t := by
  intro xs ys len
  have fix : mapVars (restrictVars n) 0 t = t := eq_of_beq h
  let act : Action := fun d i => mapVars (replace xs) d (restrictVars n d i)
  have left : ∀ d i, mapVars (replace (xs ++ ys)) (d+0)
      (restrictVars n d i) = act d i := by
    intro d i
    unfold act restrictVars
    split
    · rename_i hi
      have l : i < xs.length := by omega
      simp [mapVars,replace,show ¬i+d < d by omega,List.getElem?_append_left l,
        List.getElem?_eq_getElem l]
    · simp [mapVars]
  have a := fusion _ _ _ 0 left t 0
  have b := fusion (restrictVars n) (replace xs) act 0 (by intros; rfl) t 0
  rw [fix] at a b
  exact a.trans b.symm

theorem scopedResult {row : Row} (h : rowClosed row = true) :
    ∀ t ∈ row.result, Scoped row.fields.length t :=
  fun _ ht => scopedAt (List.all_eq_true.mp h _ ht)

theorem dropPrefix (ys xs : List Expr) (t : Expr) :
    Yuta.Term.subst (ys ++ xs) (lift ys.length t) = Yuta.Term.subst xs t := by
  refine fusion (shift ys.length) (replace (ys ++ xs)) (replace xs) 0 ?_ t 0
  intro d i
  simp [shift,mapVars,replace,show ¬i+ys.length+d < d by omega,
    List.getElem?_append_right (show ys.length ≤ i+ys.length by omega)]
  split <;> simp_all <;> omega

private theorem revInd {α : Type} {motive : List α → Prop} (xs : List α)
    (nil : motive []) (append_singleton : ∀ xs x, motive xs → motive (xs ++ [x])) :
    motive xs := by
  suffices a : ∀ ys : List α, motive ys.reverse by simpa using a xs.reverse
  intro ys
  induction ys with
  | nil => exact nil
  | cons x ys ih => rw [List.reverse_cons]; exact append_singleton _ _ ih

theorem restoreLayout (id : String) (p : Routes) (m : Expr) (bs xs : List Expr)
    (bits : List Bool) (len : bits.length = xs.length) :
    let args := (inputs id p m bs xs bits).reverse
    args.length = (layout bits.reverse).1 ∧
      (layout bits.reverse).2.map (Yuta.Term.subst args) = xs.reverse := by
  induction xs using revInd generalizing bits with
  | nil =>
    have : bits = [] := List.eq_nil_of_length_eq_zero len
    subst bits
    exact ⟨rfl,rfl⟩
  | append_singleton xs x ih =>
    induction bits using revInd with
    | nil => simp at len
    | append_singleton rs r _ =>
      simp at len
      obtain ⟨a,b⟩ := ih rs len
      let u := (inputs id p m bs xs rs).reverse
      let extra := if r then [Expr.elim id p m bs x,x] else [x]
      have eq : (inputs id p m bs (xs ++ [x]) (rs ++ [r])).reverse = extra ++ u := by
        unfold u inputs extra
        rw [List.zip_append (by omega),List.flatMap_append,List.reverse_append]
        cases r <;> simp
      have tail : ((layout rs.reverse).2.map (lift extra.length)).map
          (Yuta.Term.subst (extra ++ u)) = xs.reverse := by
        rw [List.map_map,← b]
        exact List.map_congr_left fun t _ => dropPrefix extra u t
      have first : Yuta.Term.subst (extra ++ u) (.var (extra.length-1)) = x := by
        unfold extra
        cases r <;> simp [Yuta.Term.subst,mapVars,lift_zero]
      have w : extra.length = (if r then 2 else 1) := by cases r <;> rfl
      simp only [eq,List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append,
        layout,← w,List.length_append,List.map_cons,first,tail]
      exact ⟨congrArg (extra.length + ·) a,trivial⟩

theorem branchResult {id : String} {row : Row} {bits : List Bool} {m : Expr} {s : Branch}
    (ok : branchScope id row bits m = .ok s)
    (closed : rowClosed row = true) (p : Routes) (j : Nat) (bs xs : List Expr)
    (arity : xs.length = row.fields.length) :
    Yuta.Term.subst (inputs id p m bs xs bits).reverse (s.goal id j row m) =
      apps m (row.result.map (Yuta.Term.subst xs.reverse) ++ [.intro id j xs]) := by
  unfold branchScope at ok
  cases h : buildScope id row bits m with
  | error => rw [h] at ok; contradiction
  | ok b =>
    simp [h,Bind.bind,Except.bind,Pure.pure,Except.pure,throw] at ok
    split at ok
    · rename_i guard
      simp at guard
      obtain ⟨⟨len,width⟩,vars⟩ := guard
      obtain ⟨a,c⟩ := restoreLayout id p m bs xs bits (len.trans arity.symm)
      cases ok
      exact resultType _ _ _ _ _ _ _ arity (a.trans width.symm) (vars.symm ▸ c) (scopedResult closed)
    · contradiction

#print axioms branchResult
end Yuta.Metatheory
