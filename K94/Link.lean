import K93.Link

namespace Yuta.K94
open K92 K93

inductive Images (r : Registry) (n : Nat) :
    List Key → List Port → List T → Prop where
  | nil : Images r n [] [] []
  | cons {k ks ps ts} {x : Export} {p : Port} :
    choose r k = .ok x → equal r.publicEnv n x.ty p.ty = .ok () →
    Images r n ks ps ts → Images r n (k::ks) (p::ps) (x.term::ts)

-- A successful recheck ties every law, the resulting type and emitted IR
-- to the very same substitution. This does not eliminate the recheck.
structure Evidence (ps : Assembly) (c : Client) (keys : List Key)
    (qs : List T) (n : Nat) (x : Linked) : Prop where
  binding : x.binding = keys
  checked : ∃ r u ts info,
    build ps n = .ok r ∧ prepare r c n = .ok u ∧
    Images r n keys u.ports ts ∧
    x.goals = u.laws.map (plug r.full ts) ∧
    x.goals.length = qs.length ∧
    (∀ (j : Nat) t q, x.goals[j]? = some t → qs[j]? = some q →
      verifyOne r u.names n j t q = .ok ()) ∧
    judge r.full n [] (plug r.full ts u.body) = .ok info ∧
    equal r.full n info.ty (plug r.full ts u.result) = .ok () ∧
    x.code = info.ir

private theorem step {a : Except ε α} {f : α → Except ε β} {b : β}
    (h : a >>= f = .ok b) : ∃ x, a = .ok x ∧ f x = .ok b := by
  cases a with
  | error => contradiction
  | ok x => exact ⟨x,rfl,h⟩

private theorem success {a : Result α} {b : α} (h : kernel a = .ok b) :
    a = .ok b := by
  cases a <;> cases h; rfl

theorem selected {r n seen keys ports ts}
    (h : selectTerms r n seen keys ports = .ok ts) : Images r n keys ports ts := by
  induction keys generalizing ports ts seen with
  | nil =>
    cases ports <;> rw [selectTerms] at h <;> cases h
    exact .nil
  | cons k ks ih =>
    cases ports with
    | nil => simp [selectTerms] at h
    | cons p ps =>
      rw [selectTerms] at h
      obtain ⟨x,hx,h⟩ := step h
      obtain ⟨⟨⟩,ha,h⟩ := step h
      dsimp only at h
      split at h
      · contradiction
      obtain ⟨_,rest,h⟩ := step h
      cases h
      exact .cons hx (success ha) (ih rest)

theorem linked {ps c keys qs n x} (h : assemble ps c keys qs n = .ok x) :
    Evidence ps c keys qs n x := by
  unfold assemble at h
  obtain ⟨r,hr,h⟩ := step h
  obtain ⟨u,hu,h⟩ := step h
  dsimp only at h
  split at h
  · contradiction
  obtain ⟨ts,sel,h⟩ := step h
  obtain ⟨⟨⟩,laws,h⟩ := step h
  obtain ⟨out,ho,h⟩ := step h
  obtain ⟨⟨⟩,ht,h⟩ := step h
  cases h
  obtain ⟨len,all⟩ := (coverage ..).mp laws
  exact ⟨rfl,r,u,_,out,hr,hu,selected sel,rfl,len,by simpa using all,success ho,success ht,rfl⟩

theorem exchanged {ps extra c old new n x y}
    (h : exchange ps extra c old new n = .ok (x,y)) :
    Evidence ps c old.binding old.proofs n x ∧
    Evidence (ps ++ extra) c new.binding new.proofs n y := by
  unfold exchange at h
  obtain ⟨_,ha,h⟩ := step h
  obtain ⟨_,hb,h⟩ := step h
  cases h
  exact ⟨linked ha,linked hb⟩

end Yuta.K94
