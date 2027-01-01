import Yuta.Surface_Cases

/-! The equality families of the second reading: when such a type has a
meaning, `refl`, and what a member says. -/
namespace Surface.Reread
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory
open _root_.Yuta.Typing (Sig Declared Decl)
open Yuta.Admission.Moves (Even El Ty Vals Shut Ev)

theorem reflexive (ys : List Expr) (x : Expr) (θ : SigMap) :
    ((((List.range ys.length).reverse.map fun i => Expr.var (i+1)) ++ [Expr.var 0,Expr.var 0]).map θ.act).map (Yuta.Term.subst (ys ++ [x]).reverse) = ys ++ [x,x] := by
  have at_ : ∀ i, Yuta.Term.subst (ys ++ [x]).reverse (.var i) = (((ys ++ [x]).reverse)[i]?).getD (.var (i-(ys ++ [x]).reverse.length)) := by
    intro i; rw [← runPlug,runVar]; rfl
  rw [List.map_append,List.map_append]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro i a b
      simp only [List.getElem_map,List.getElem_reverse,List.getElem_range,List.length_range,SigMap.act,at_]
      rw [List.reverse_append]
      simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.getElem?_cons_succ]
      rw [List.getElem?_eq_getElem (by simp; omega)]
      simp only [Option.getD_some,List.getElem_reverse]
      congr 1; omega
  · have z : Yuta.Term.subst (x::ys.reverse) (.var 0) = x := by rw [← runPlug,runVar]; rfl
    simp [SigMap.act,z]

variable {d : Sig} (D : Declared d) (shut : d.holes = []) {θ : SigMap} (cl : θ.Closed) {v : View} {key : String} {g : Decl} {types : List Expr} {last : Expr}
  (shown : ¬ Hidden v key) (S : Stands θ d v key (equalityShape (types ++ [last]) last) g)
include D shut cl shown S

omit shown in
theorem equalForm {ix : List Expr} {A x y : Expr} (w : Vals d.fams [] ((types.map Binder.index).map θ.binder) ix)
    (e : Yuta.Term.subst ix.reverse (θ.act last) = A) (mx : El d.fams x A) (my : El d.fams y A) : Ty d.fams (.fam (θ.fam key).name ((θ.fam key).args ++ (ix ++ [x,y]))) := by
  refine Ty.famFrom D shut S.found S.front (Vals.retype ?_ S.indices.symm)
  simp only [equalityShape,List.map_append,List.append_assoc]
  refine w.append ⟨by rw [List.append_nil]; exact e ▸ mx,?_,trivial⟩
  show El _ y (Yuta.Term.subst (x::(ix.reverse ++ [])) (θ.act (Yuta.Term.lift 1 last)))
  rw [SigMap.actLift cl,List.append_nil,← runPlug,← plugSnoc,snocLift,runPlug,e]
  exact my

omit cl in
/-- `refl` is a member of every equality of a value with itself. -/
theorem equalRefl {ix : List Expr} {x : Expr} (h : Ty d.fams (.fam (θ.fam key).name ((θ.fam key).args ++ (ix ++ [x,x])))) :
    El d.fams (.intro (θ.fam key).name 0 ((θ.fam key).args ++ (ix ++ [x]))) (.fam (θ.fam key).name ((θ.fam key).args ++ (ix ++ [x,x]))) := by
  have v := (h.ofFamFrom D shut S.found S.front).retype S.indices
  have len := v.length
  simp only [equalityShape,List.map_append,List.length_append,List.length_map,List.length_cons,List.length_nil] at v len
  have v := (Vals.split (xs := ix ++ [x]) (ys := [x]) (bs := (types.map Binder.index).map θ.binder ++ [θ.binder (Binder.index last)]) (by simp; omega)
    (by simpa using v)).1
  obtain ⟨r,tag,fe,re⟩ := S.tag (j := 0) shown rfl
  have r := El.introAt D shut S.found (S.first shown) (j := 0) (ys := ix ++ [x]) tag (by
    refine Vals.retype ?_ fe.symm; simpa [equalityShape,Field.binding,Function.comp_def,Binder.index] using v)
  have e : types.length = ix.length := by omega
  have r := r.conv (.results re _)
  simp only [equalityShape,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel,e] at r
  rw [reflexive ix x θ] at r
  exact r

omit cl in
/-- A closed proof of an equation says that both sides are equal. -/
theorem equalSays {ix : List Expr} {t x y : Expr} (h : El d.fams t (.fam (θ.fam key).name ((θ.fam key).args ++ (ix ++ [x,y])))) (c : Shut t)
    (ci : ∀ z ∈ ix ++ [x,y], Shut z) : Ev x y := by
  obtain ⟨j,r,zs,tag,_,_,v,l⟩ := h.dataAt D shut S.found (S.first shown) c ci
  obtain ⟨row,tag,fe,re⟩ := S.row shown tag
  have v := v.retype fe
  have l := Ev.back re l
  have j0 : j = 0 := by
    have := (List.getElem?_eq_some_iff.mp tag).1
    simp [equalityShape] at this; exact this
  subst j0
  cases Option.some.inj tag
  have len := v.length
  simp only [List.length_map,List.length_append,List.length_cons,List.length_nil] at len
  obtain ⟨ys,z,rfl⟩ : ∃ ys z, zs = ys ++ [z] := by
    rcases List.eq_nil_or_concat zs with rfl | ⟨ys,z,rfl⟩
    · simp at len
    · exact ⟨ys,z,by simp⟩
  have e : types.length = ys.length := by simp at len; omega
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel,e] at l
  rw [reflexive ys z θ] at l
  have size := l.size
  simp only [List.length_append,List.length_cons,List.length_nil] at size
  have size : ix.length = ys.length := by omega
  have a := l.get (i := ix.length) (x := x) (y := z) (by simp) (by simp [size])
  have b := l.get (i := ix.length+1) (x := y) (y := z) (by simp) (by simp [size])
  exact a.trans b.symm
end Surface.Reread
