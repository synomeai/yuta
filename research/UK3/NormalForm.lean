import research.UK3.ClosedEvaluation
import research.UK3.Fuel
import research.UK3.Machine

namespace UK3
open UK2

private def Resolved (t : Expr) := ∀ ds, expand ds t = t

private theorem normalChildren {n}
    (ih : ∀ {t u}, norm n t = .ok u → Resolved u → normal u = true)
    {xs ys} (h : List.mapM (norm n) xs = .ok ys)
    (cl : ∀ ds, ys.map (expand ds) = ys) : (ys.map normal).all id = true := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs rec =>
    simp only [List.mapM_cons,bindOK,pureOK] at h
    obtain ⟨_,a,_,b,rfl⟩ := h
    simp only [List.map_cons,List.cons.injEq] at cl
    simp only [List.map_cons,List.all_cons,id_eq,Bool.and_eq_true]
    exact ⟨ih a (fun ds => (cl ds).1),rec b (fun ds => (cl ds).2)⟩

-- 'normal' also rejects residual globals. This side condition follows
-- from typing in the empty global table, even for open local contexts.
private theorem completeForm {n t u} (h : norm n t = .ok u) (cl : Resolved u) :
    normal u = true := by
  induction n generalizing t u with
  | zero => contradiction
  | succ n ih =>
    rw [norm.eq_def] at h
    cases e : step t with
    | some v => simp only [e] at h; exact ih h cl
    | none =>
      have finish : ∀ z, (match step z with
          | some v => norm n v | _ => pure z) = .ok u →
          (step z = none → Resolved z → normal z = true) → normal u = true := by
        intro z k q
        cases w : step z <;> simp only [w] at k
        · cases k; exact q w cl
        · exact ih k cl
      simp only [e] at h
      cases t <;> simp only [bindOK,pureOK] at h
      case univ | var => obtain ⟨z,eq,b⟩ := h; apply finish z b; subst z; intros; simp [normal]
      case global key =>
        obtain ⟨_,rfl,b⟩ := h
        apply finish (.global key) b
        intro _ fixed
        have no := fixed [(key,.univ 0)]
        simp [expand] at no
      case pi | lam | sigma | app =>
        obtain ⟨_,a,_,b,z,eq,last⟩ := h
        apply finish z last
        subst z
        intro none fixed
        simp [Resolved,expand] at fixed
        have l := ih a (fun ds => (fixed ds).1)
        have r := ih b (fun ds => (fixed ds).2)
        simp [normal, *]
      case pack | split =>
        obtain ⟨_,a,_,b,_,c,z,eq,last⟩ := h
        apply finish z last
        subst z
        intro none fixed
        simp [Resolved,expand] at fixed
        have l := ih a (fun ds => (fixed ds).1)
        have r := ih b (fun ds => (fixed ds).2.1)
        have s := ih c (fun ds => (fixed ds).2.2)
        simp [normal, *]
      case fam | intro =>
        obtain ⟨_,a,z,eq,last⟩ := h
        apply finish z last
        subst z
        intro _ fixed
        simp [Resolved,expand] at fixed
        simpa only [normal] using normalChildren ih a fixed
      case elim =>
        obtain ⟨_,a,_,b,_,c,z,eq,last⟩ := h
        apply finish z last
        subst z
        intro none fixed
        simp only [Resolved,expand,Expr.elim.injEq,true_and] at fixed
        have l := ih a (fun ds => (fixed ds).1)
        have r := normalChildren ih b (fun ds => (fixed ds).2.1)
        have s := ih c (fun ds => (fixed ds).2.2)
        simp [normal, *]

theorem checkedNormal {d q t u n} (h : Request.check q d t = .ok ())
    (e : norm n (expanded d t) = .ok u) : normal u = true :=
  completeForm e (Delta.noGlobals (Delta.expandedNorm h e) rfl)

#print axioms checkedNormal
end UK3
