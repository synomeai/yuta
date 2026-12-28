import research.CheckerRuleUnspent
import research.CheckerRuleNormalization

/-! Why a case that proves `Zero == Suc(n)` can be left out: no closed term
has the type of an equation between two different constructors. -/
namespace UK3
open UK2 Expr

private theorem parIntro {k i xs u} (p : Par (.intro k i xs) u) : ∃ ys, u = .intro k i ys := by
  cases p with
  | intro _ => exact ⟨_,rfl⟩

private theorem starIntro {k i t u} (p : Star t u) : ∀ {xs}, t = .intro k i xs → ∃ ys, u = .intro k i ys := by
  induction p with
  | refl => exact fun e => ⟨_,e⟩
  | cons l _ ih => intro xs e; subst e; obtain ⟨_,e⟩ := parIntro l; exact ih e

theorem apart {d : Env} {key A t k i xs k' j ys} (ok : d.audit true = .ok ())
    (found : family d key = .ok ⟨[A,lift 1 A],[⟨[.stored (.index A)],[.var 0,.var 0]⟩]⟩)
    (h : Judges d [] t (.fam key [.intro k i xs,.intro k' j ys])) : k = k' ∧ i = j := by
  have h := Delta.auditedExpansion ok h
  have sc : Env.scoped {d with globals := []} = true := by
    simpa only [Env.scoped,List.all_nil,Bool.true_and] using (Bool.and_eq_true _ _ |>.mp (Env.auditScoped ok)).2
  obtain ⟨b,u,run⟩ := (strongNormalization ok .nil h).halts
  have h' := multiType sc h (Compute.star run)
  simp only [expanded,UK2.expand,List.map_cons,List.map_nil] at h'
  have good : normal false u = true := completeForm run (Delta.noGlobals h' rfl)
  obtain ⟨_,l,r⟩ := Canonical.equalityValue (d := {d with globals := []}) found h' good
  obtain ⟨_,e⟩ := starIntro l rfl
  obtain ⟨_,f⟩ := starIntro r rfl
  cases e.symm.trans f
  exact ⟨rfl,rfl⟩

#print axioms apart
end UK3
