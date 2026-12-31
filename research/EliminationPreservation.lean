import Yuta.Kernel.Spine
import Yuta.Kernel.Signature
import research.ArgumentSpine
import Yuta.Kernel.Inversion

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)
namespace Yuta.Metatheory
open Yuta.Term Expr
variable {d : Env} {g : Ctx} {key : String} {p : Routes} {m : Expr} {bs : List Expr}

theorem introInfo {n live j xs f a} (found : family d key = .ok f)
    (h : infer d n live g (.intro key j xs) = .ok a) :
    ∃ row, f.rows[j]? = some row ∧ Inst d g [] (row.fields.map (Field.binding key)) xs ∧
      a.ty = .fam key (row.result.map (Yuta.Term.subst xs.reverse)) := by
  cases n with
  | zero => rw [infer] at h; contradiction
  | succ n =>
    simp only [infer,bindOK,checkArgs] at h
    obtain ⟨_,eq,h⟩ := h
    rw [found] at eq
    cases eq
    split at h
    · rename_i tag
      rw [bindOK] at h
      obtain ⟨_,args,h⟩ := h
      cases h
      exact ⟨_,tag,arguments (sound d n) args,rfl⟩
    · contradiction

theorem iotaTyped (sc : RowScopes d) {j xs f a live n ix u}
    (el : Elimination d g key p m bs f)
    (subj : infer d n live g (.intro key j xs) = .ok a)
    (ty : compute a.ty = .ok (.fam key ix))
    (red : step (.elim key p m bs (.intro key j xs)) = some u) :
    TypesWith Listed (asSig d) g u (apps m (ix ++ [.intro key j xs])) := by
  obtain ⟨row,tag,args,eq⟩ := introInfo el.found subj
  have idx := List.getElem?_eq_some_iff.mp tag
  have ja : j < bs.length := by rw [el.arms]; exact idx.choose
  have jr : j < p.length := by rw [el.routes]; exact idx.choose
  have arm := List.getElem?_eq_getElem ja
  have route := List.getElem?_eq_getElem jr
  have z : f.rows.zipIdx[j]? = some (row,j) := by simp [tag]
  obtain ⟨s,scope,fn⟩ := selected el.methods (List.mem_of_getElem? (zipAt z (zipAt route arm)))
  obtain ⟨fields,closed⟩ := sc _ _ el.found row (List.mem_of_getElem? tag)
  have term := applyArm el scope fields closed args fn
  have len : p[j].length = xs.length := (built scope).2.trans (by simpa using (Yuta.Typing.instLength args).symm)
  rw [dispatch arm route len] at red
  cases red
  rw [eq] at ty
  refine .conv term ?_
  unfold apps
  rw [List.foldl_append,List.foldl_append]
  exact ((Compute.star ty).join.fam m).app (.refl _)

theorem inferIota (sc : RowScopes d) {n live x a u}
    (ok : infer d n live g (.elim key p m bs x) = .ok a)
    (red : step (.elim key p m bs x) = some u) : TypesWith Listed (asSig d) g u a.ty := by
  cases x with
  | intro k j xs =>
    by_cases eq : key = k
    · subst k
      cases n with
      | zero => rw [infer] at ok; contradiction
      | succ n =>
        simp only [infer,bindOK] at ok
        obtain ⟨_,found,h⟩ := ok
        split at h
        · rename_i coverage
          simp at coverage
          simp only [bindOK] at h
          obtain ⟨_,mot,_,land,_,conv,_,subj,_,ty,h⟩ := h
          split at h
          · split at h
            · rename_i r
              have e := eq_of_beq r
              subst_vars
              rw [bindOK] at h
              obtain ⟨_,arms,h⟩ := h
              cases h
              exact iotaTyped sc ⟨found,coverage.1,coverage.2,
                ⟨_,convert (.conv (sound d n mot) (.computed land)) conv⟩,methods (sound d n) arms⟩ subj ty red
            · contradiction
          · contradiction
        · contradiction
    · simp [step,eq,guard] at red; contradiction
  | _ => simp [step] at red

end Yuta.Metatheory
