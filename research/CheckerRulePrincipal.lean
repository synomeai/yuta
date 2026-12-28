import Yuta.Kernel.UK3.Principal
import research.CheckerRuleGlobalProof
import research.CheckerRuleFamilyClean
import research.CheckerRuleUnique

namespace UK3
open UK2

theorem auditNames {d : Env} (ok : d.audit true = .ok ()) : UniqueNames d.globals := by
  obtain ⟨out,h⟩ := Delta.familyPrefix ok
  have aux : ∀ (xs : List Entry) (env : Env), forIn xs env Delta.extendOne = .ok out →
      UniqueNames env.globals → UniqueNames (xs.reverse ++ env.globals) := by
    intro xs
    induction xs with
    | nil => intros; assumption
    | cons e xs ih =>
      intro env h prev
      rw [List.forIn_cons,bindOK] at h
      obtain ⟨_,x,tail⟩ := h
      unfold Delta.extendOne at x
      cases src : e.source with
      | moduleInput | external => rw [src] at x; contradiction
      | definition body =>
        simp only [src,Bool.not_true,Bool.false_eq_true,ite_false,bindOK] at x
        obtain ⟨_,check,eq⟩ := x
        cases eq
        obtain ⟨fresh,_,rfl⟩ := Delta.extendInfo check src
        simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
        apply ih _ tail
        intro a ha b hb eq
        cases List.mem_cons.mp ha with
        | inl h =>
          subst a
          cases List.mem_cons.mp hb with
          | inl h => exact h.symm
          | inr h => exact False.elim (fresh _ h eq.symm)
        | inr h =>
          cases List.mem_cons.mp hb with
          | inl k => subst b; exact False.elim (fresh _ h eq)
          | inr k => exact prev _ h _ k eq
  simpa using aux _ _ h (by simp [UniqueNames])

theorem typeUnique {d g t a b} (ok : d.audit true = .ok ())
    (j : Judges d g t a) (k : Judges d g t b) : Join a b :=
  uniqueByNames (auditNames ok) j k

#print axioms typeUnique
end UK3
