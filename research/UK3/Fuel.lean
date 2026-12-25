import research.UK3.Unique
namespace UK3
open UK2

private theorem mapMore {n m : Nat}
    (ih : ∀ {t u}, norm n t = .ok u → norm m t = .ok u)
    {xs ys} (h : List.mapM (norm n) xs = .ok ys) : List.mapM (norm m) xs = .ok ys := by
  induction xs generalizing ys with
  | nil => exact h
  | cons x xs rec =>
    simp only [List.mapM_cons,bindOK,pureOK] at h ⊢
    obtain ⟨_,a,_,b,rfl⟩ := h
    exact ⟨_,ih a,_,rec b,rfl⟩

theorem normMonotone {n t u} (h : norm n t = .ok u) {m} (le : n ≤ m) : norm m t = .ok u := by
  induction n generalizing t u m with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have more : ∀ {a b}, norm n a = .ok b → norm m a = .ok b := fun k => ih k (by omega)
      rw [norm.eq_def] at h ⊢
      cases e : step t with
      | some v => simp only [e] at h ⊢; exact more h
      | none =>
        have finish : ∀ z, (match step z with
            | some v => norm n v | _ => pure z) = .ok u →
            (match step z with | some v => norm m v | _ => pure z) = .ok u := by
          intro z k
          cases s : step z <;> simp only [s] at k ⊢
          · exact k
          · exact more k
        simp only [e] at h ⊢
        cases t <;> simp only [bindOK,pureOK] at h ⊢
        case var | univ | global => obtain ⟨z,a,b⟩ := h; exact ⟨z,a,finish z b⟩
        case pi | lam | sigma | app =>
          obtain ⟨_,a,_,b,z,c,d⟩ := h
          exact ⟨_,more a,_,more b,z,c,finish z d⟩
        case pack | split =>
          obtain ⟨_,a,_,b,_,c,z,d,f⟩ := h
          exact ⟨_,more a,_,more b,_,more c,z,d,finish z f⟩
        case intro | fam =>
          obtain ⟨_,a,z,b,c⟩ := h
          exact ⟨_,mapMore more a,z,b,finish z c⟩
        case elim =>
          obtain ⟨_,a,_,b,_,c,z,d,f⟩ := h
          exact ⟨_,more a,_,mapMore more b,_,more c,z,d,finish z f⟩

theorem normUnique {t n m a b} (h : norm n t = .ok a) (k : norm m t = .ok b) : a = b :=
  Except.ok.inj ((normMonotone h (Nat.le_max_left n m)).symm.trans
    (normMonotone k (Nat.le_max_right n m)))

#print axioms normMonotone
end UK3
