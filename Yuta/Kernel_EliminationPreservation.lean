import Yuta.Kernel_Spine
import Yuta.Kernel_Signature
import Yuta.Kernel_StrongReduction
import Yuta.Kernel_ArgumentSpine
import Yuta.Kernel_Inversion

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

theorem _root_.Yuta.Typing.TypesWith.elimInfo {d g key p m bs x A}
    (ty : TypesWith Listed (asSig d) g (.elim key p m bs x) A) :
    ∃ f a, Elimination d g key p m bs f ∧ TypesWith Listed (asSig d) g x a := by
  obtain ⟨_,_,_,f,r,l,h,s,b,_⟩ := ty.shape
  exact ⟨_,_,⟨f,r,l,⟨_,h⟩,b⟩,s⟩

theorem armType (sc : RowScopes d) {p bs f j xs ty ix arm bits}
    (el : Elimination d g key p m bs f) (subj : TypesWith Listed (asSig d) g (.intro key j xs) ty)
    (v : Join ty (.fam key ix)) (a : bs[j]? = some arm) (r : p[j]? = some bits) :
    TypesWith Listed (asSig d) g (apps arm (inputs key p m bs xs bits)) (apps m (ix ++ [.intro key j xs])) := by
  obtain ⟨_,row,found,tag,args,h⟩ := subj.shape
  rw [el.found] at found; cases found
  obtain ⟨_,scope,fn⟩ := selected el.methods (caseMember tag a r)
  obtain ⟨fields,closed⟩ := sc _ _ el.found row (List.mem_of_getElem? tag)
  apply (applyArm el scope fields closed args fn).conv
  unfold apps; rw [List.foldl_append,List.foldl_append]
  exact ((Yuta.Typing.Meet.of (h.trans v)).2.apps m).app (.refl _)

theorem inferIota (sc : RowScopes d) {n live x a u}
    (ok : infer d n live g (.elim key p m bs x) = .ok a)
    (red : step (.elim key p m bs x) = some u) : TypesWith Listed (asSig d) g u a.ty := by
  obtain ⟨j,xs,_,_,rfl,arm,route,_,rfl⟩ := stepElim red
  obtain ⟨_,_,_,found,r,b,mt,subj,methods,out⟩ := (sound d n ok).shape
  exact .conv (armType sc ⟨found,r,b,⟨_,mt⟩,methods⟩ subj (.refl _) arm route) out

end Yuta.Metatheory
