import research.UK3.Compute
import research.UK3.Meaning

/-! `UK2.compute` and `UK2.norm` give the same term whenever both return, on
open terms and on terms with names as well. -/
namespace UK3.Compute
open UK2

private theorem normedChildren {n} (ih : ∀ {t u}, norm n t = .ok u → settled u = true)
    {xs ys} (h : List.mapM (norm n) xs = .ok ys) : (ys.map settled).all id = true := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs rec =>
    simp only [List.mapM_cons,UK3.bindOK,UK3.pureOK] at h
    obtain ⟨_,a,_,b,rfl⟩ := h
    simp only [List.map_cons,List.all_cons,id_eq,Bool.and_eq_true]
    exact ⟨ih a,rec b⟩

theorem normSettled {n t u} (h : norm n t = .ok u) : settled u = true := by
  induction n generalizing t u with
  | zero => contradiction
  | succ n ih =>
    rw [norm.eq_def] at h
    cases e : step t with
    | some v => simp only [e] at h; exact ih h
    | none =>
      have finish : ∀ z, (match step z with
          | some v => norm n v | _ => pure z) = .ok u →
          (step z = none → settled z = true) → settled u = true := by
        intro z k q
        cases w : step z <;> simp only [w] at k
        · cases k; exact q w
        · exact ih k
      simp only [e] at h
      cases t <;> simp only [UK3.bindOK,UK3.pureOK] at h
      case univ | var | global => obtain ⟨z,eq,b⟩ := h; apply finish z b; subst z; intros; simp [settled]
      case pi | lam | sigma | app =>
        obtain ⟨_,a,_,b,z,eq,last⟩ := h
        apply finish z last
        subst z
        intro none
        have l := ih a
        have r := ih b
        simp [settled, *]
      case pack | split =>
        obtain ⟨_,a,_,b,_,c,z,eq,last⟩ := h
        apply finish z last
        subst z
        intro none
        have l := ih a
        have r := ih b
        have s := ih c
        simp [settled, *]
      case fam | intro =>
        obtain ⟨_,a,z,eq,last⟩ := h
        apply finish z last
        subst z
        intro _
        simpa only [settled] using normedChildren ih a
      case elim =>
        obtain ⟨_,a,_,b,_,c,z,eq,last⟩ := h
        apply finish z last
        subst z
        intro none
        have l := ih a
        have r := normedChildren ih b
        have s := ih c
        simp [settled, *]

theorem agrees {b n t u w} (h : computeAt b t = .ok u) (k : norm n t = .ok w) : u = w :=
  unique ((star h).join.symm.trans (normStar k).join) (correct h).2 (normSettled k)

#print axioms agrees
end UK3.Compute
