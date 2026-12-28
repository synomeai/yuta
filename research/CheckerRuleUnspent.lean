import research.CheckerRuleNormalization

/-! Proofs checked where nothing is consumed. `infer` with `live = false`
counts no use, so one proof may name a single-use value any number of times.
Usage is no part of `Judges`, and consistency needs only `Judges`. -/
namespace UK3
open UK2 Expr

-- No closed term has the type of a family without constructors.
theorem uninhabited {d : Env} {key ix t} {f : Family} (ok : d.audit true = .ok ())
    (found : family d key = .ok f) (empty : f.rows = []) (h : Judges d [] t (.fam key ix)) :
    False := by
  have j := Delta.auditedExpansion ok h
  have sc : Env.scoped {d with globals := []} = true := by
    simpa only [Env.scoped,List.all_nil,Bool.true_and] using (Bool.and_eq_true _ _ |>.mp (Env.auditScoped ok)).2
  obtain ⟨b,u,run⟩ := (strongNormalization ok .nil j).halts
  have j' := multiType sc j (Compute.star run)
  simp only [expanded,UK2.expand] at j'
  have bad := Canonical.noNormal (d := {d with globals := []}) found empty j'
  have good : normal false u = true := completeForm run (Delta.noGlobals j' rfl)
  rw [good] at bad
  contradiction

-- The checker that counts nothing accepts no proof of a false law.
theorem unspentConsistency {d : Env} {n key ix t p} {f : Family} (ok : d.audit true = .ok ())
    (found : family d key = .ok f) (empty : f.rows = [])
    (h : infer d n false [] t = .ok p) (e : same p.ty (.fam key ix) = .ok ()) : False :=
  uninhabited ok found empty (convert (sound d n h) e)

#print axioms unspentConsistency
end UK3
