import research.kernel.UK3.Principal
namespace UK3
open UK2

theorem Judges.elimInfo {d g key p m bs x A}
    (ty : Judges d g (.elim key p m bs x) A) :
    ∃ f a, Elimination d g key p m bs f ∧ Judges d g x a := by
  generalize eq : Expr.elim key p m bs x = t at ty
  induction ty using Judges.rec (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ => True) with
  | conv _ _ ih => exact ih eq
  | elim f r l h s _ b _ _ _ => cases eq; exact ⟨_,_,⟨f,r,l,⟨_,h⟩,b⟩,s⟩
  | _ => first | trivial | contradiction

theorem armCosts {d g key p m bs j xs u bits arm A} (ok : d.scoped = true)
    (ty : Judges d g (.elim key p m bs (.intro key j xs)) A)
    (use : Spends d g (.elim key p m bs (.intro key j xs)) u)
    (a : bs[j]? = some arm) (r : p[j]? = some bits) :
    ∃ v, Spends d g (apps arm (inputs key p m bs xs bits)) v ∧ Within v u := by
  obtain ⟨_,_,el,subj⟩ := ty.elimInfo
  obtain ⟨_,_,found,tag,args,_⟩ := subj.shape
  rw [el.found] at found; cases found
  cases use with
  | elim f _ _ h arms bill =>
    rw [el.found] at f; cases f
    cases h with
    | intro fi t src =>
      rw [el.found] at fi; cases fi
      rw [tag] at t; cases t
      exact payBranch (rowScopes ok) el tag args src arms bill a r
#print axioms armCosts
end UK3
