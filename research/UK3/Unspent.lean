import research.UK3.Normalization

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
  have good : normal u = true := completeForm run (Delta.noGlobals j' rfl)
  rw [good] at bad
  contradiction

-- The checker that counts nothing accepts no proof of a false law.
theorem unspentConsistency {d : Env} {n key ix t p} {f : Family} (ok : d.audit true = .ok ())
    (found : family d key = .ok f) (empty : f.rows = [])
    (h : infer d n false [] t = .ok p) (e : same p.ty (.fam key ix) = .ok ()) : False :=
  uninhabited ok found empty (convert (sound d n h) e)

private theorem heldProof {d g t A} (j : Judges d g t A) :
    ∀ {k b T u p}, t = .app (.lam k b T u) p → Judges d g p T := by
  induction j using Judges.rec (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ => True) with
  | conv _ _ ih => exact ih
  | app fn view args _ _ =>
    intro k b T u p e
    cases e
    obtain ⟨_,_,eq⟩ := fn.shape
    have dom := (Join.pi (eq.trans view.meaning)).2.2.1
    cases args with
    | cons x _ => exact .conv (by simpa only [runEmpty,id_eq] using x) (.joined dom.symm)
  | _ => first | trivial | (intros; contradiction)

-- What the environment keeps for such a law is `(fun _ : T => c) proof`,
-- under one binder of the same kind for each proof that it names. Firing
-- those binders leaves the law and its proof, still typed.
theorem held {d : Env} {w A k b T u p} (ok : d.audit true = .ok ())
    (j : Judges d [] w A) (r : Star w (.app (.lam k b T u) p)) : Judges d [] p T :=
  heldProof (multiType (Env.auditScoped ok) j r) rfl

theorem heldConsistency {d : Env} {w A k b u p key ix} {f : Family} (ok : d.audit true = .ok ())
    (found : family d key = .ok f) (empty : f.rows = []) (j : Judges d [] w A)
    (r : Star w (.app (.lam k b (.fam key ix) u) p)) : False :=
  uninhabited ok found empty (held ok j r)

#print axioms unspentConsistency
#print axioms heldConsistency
end UK3
