import Yuta.Ownership_AutoRegion_Deforest

/-! Discharge the input-shape condition with the existing machine relation.
No second traversal at run time. The indices and head type are arbitrary. -/
namespace AutoRegion.Deforest
open Surface.Machine Yuta.Term Yuta.Observation Yuta.Metatheory YutaUsage
open Yuta.Admission (Fams place)

theorem shape {D : Fams} {k : String} {f : Yuta.Typing.Decl} {nil cons : Row}
    {hd : Field} {m : Grant} {ix : List Expr}
    (sig : Yuta.Typing.Tidy D.sig) (decl : D.sig.find k = some f)
    (rows : f.shape.rows = [nil,cons]) (empty : nil.fields = [])
    (step : cons.fields = [hd,.child m ix]) (live : m.live = true)
    {v t on} (h : Holds D on v t) (runtime : on = true)
    {indices} (ty : Yuta.Typing.Types D.sig [] t (.fam k indices)) : Spine v := by
  induction h generalizing indices with
  | absent => contradiction
  | type q h => exact (noType sig q h ty (.refl _) rfl (by simp)).elim
  | pair q =>
    obtain ⟨_,o,r⟩ := Yuta.Typing.Types.origin (Yuta.Typing.multiType sig ty q)
    cases o with | pack _ j _ => cases Canonical.Join.head (j.symm.trans r) rfl rfl
  | fn q =>
    rw [place] at q
    obtain ⟨_,o,r⟩ := Yuta.Typing.Types.origin (Yuta.Typing.multiType sig ty q)
    cases o with | lam => cases Canonical.Join.head r rfl rfl
  | @node _ key j xs vs _ f0 row path found tag flen vlen has ih =>
    obtain ⟨_,o,eq⟩ := Yuta.Typing.Types.origin (Yuta.Typing.multiType sig ty path)
    cases o with | intro df dr fields =>
      cases Canonical.Join.head eq rfl rfl
      cases found.symm.trans decl
      cases found.symm.trans df
      cases tag.symm.trans dr
      rw [rows] at tag
      match j with
      | 0 =>
        simp at tag
        subst row
        rw [empty] at flen
        have : vs = [] := List.eq_nil_of_length_eq_zero (vlen.trans flen.symm)
        subst vs
        exact .nil
      | 1 =>
        simp at tag
        subst row
        rw [step] at fields
        simp only [List.map_cons,List.map_nil] at fields
        cases fields with
        | cons head rest =>
          cases rest with
          | cons tail done =>
            cases done
            match vs with
            | [x,t] =>
              apply Spine.cons
              simp only [Field.binding,subst,mapVars] at tail
              refine ih 1 (.child m ix) _ t (by simp [step]) rfl rfl ?_ tail
              · simp [runtime,Field.binding,live]
            | [] | [_] | _::_::_::_ => simp at vlen
      | _+2 => simp at tag

theorem typedSafe {D : Fams} {k : String} {f : Yuta.Typing.Decl} {nil cons : Row}
    {hd : Field} {m : Grant} {ix : List Expr}
    (sig : Yuta.Typing.Tidy D.sig) (decl : D.sig.find k = some f)
    (rows : f.shape.rows = [nil,cons]) (empty : nil.fields = [])
    (step : cons.fields = [hd,.child m ix]) (live : m.live = true)
    {x t indices} (h : Holds D true x t) (ty : Yuta.Typing.Types D.sig [] t (.fam k indices))
    {tab g d c out} (s : Chain.Frames tab g) (p : candidate d tab 1 c = some out) (n) :
    Keeps (Fusion.invoke n g [x] c) (Fusion.invoke n g [x] out) :=
  candidateSafe s p (shape sig decl rows empty step live h rfl ty) n

#print axioms shape
#print axioms typedSafe
end AutoRegion.Deforest
