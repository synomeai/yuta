import research.CheckerTermRequest
namespace UK3
open UK2

theorem common {a b : Expr} (h : same a b = .ok ()) :
    ∃ t, compute a = .ok t ∧ compute b = .ok t := by
  unfold same at h
  cases ha : compute a with
  | error e => rw [ha] at h; contradiction
  | ok x =>
    rw [ha] at h
    cases hb : compute b with
    | error e => rw [hb] at h; contradiction
    | ok y =>
      rw [hb] at h
      by_cases eq : (x == y) = true
      · exact ⟨x,rfl,congrArg Except.ok (eq_of_beq eq).symm⟩
      · simp [Bind.bind,Except.bind,eq,throw] at h

theorem sharing {a b : Expr} (h : same a b = .ok ()) (data : List String) :
    (compute a).toOption.map (shareShape data) =
    (compute b).toOption.map (shareShape data) := by
  obtain ⟨_,ha,hb⟩ := common h
  rw [ha,hb]

theorem inventory {q : Request} {d : Env} {t : Expr} (h : q.check d t = .ok ()) :
    ∃ u, q.measure d t true = .ok u ∧
      ∀ i : Fin (resources d q.ctx).length,
        YutaUsage.Fits ((resources d q.ctx).get i).mode (u i.val) := by
  unfold Request.check Request.inspect checkBatch batchAt at h
  cases hm : q.measure d t true with
  | error e =>
    unfold Request.measure at hm
    simp [discard,measureParts,Bind.bind,Except.bind,hm] at h
    contradiction
  | ok u =>
    refine ⟨u,rfl,?_⟩
    unfold Request.measure at hm
    simp [discard,measureParts,Pure.pure,Except.pure,Bind.bind,Except.bind,hm,throw] at h
    split at h
    · assumption
    · contradiction

theorem accepted {q : Request} {d : Env} {t : Expr} (h : q.check d t = .ok ()) :
    q.form d true = .ok () ∧ ∃ p a, infer d limit true q.ctx t = .ok p ∧
      compute p.ty = .ok a ∧ compute q.expected = .ok a ∧
      ∀ i : Fin (resources d q.ctx).length,
        YutaUsage.Fits ((resources d q.ctx).get i).mode (p.use i.val) := by
  obtain ⟨u,m,b⟩ := inventory h
  unfold Request.measure Request.measureAt at m
  cases f : q.form d true with
  | error => rw [f] at m; contradiction
  | ok v =>
    refine ⟨rfl,?_⟩
    cases r : infer d limit true q.ctx t with
    | error => simp [Bind.bind,Except.bind,f,r] at m
    | ok p =>
      cases s : same p.ty q.expected with
      | error => simp [Bind.bind,Except.bind,f,r,s] at m
      | ok w =>
        obtain ⟨a,x,y⟩ := common s
        simp [Bind.bind,Except.bind,f,r,s,Pure.pure,Except.pure] at m
        exact ⟨p,a,rfl,x,y,m.symm ▸ b⟩

#print axioms sharing
#print axioms accepted
end UK3
