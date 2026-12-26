import Yuta.Kernel.UK3.GlobalProof
import Yuta.Kernel.UK3.FamilyClean
import Yuta.Kernel.UK3.Unique

namespace UK3
open UK2

def UniqueNames (es : List Entry) := ∀ e ∈ es, ∀ f ∈ es, e.name = f.name → e = f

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

-- Only the premises determining a result type are needed for inversion.
private def Origin (d : Env) (g : Ctx) (a : Expr) : Expr → Prop
  | .var i => ∃ b, g[i]? = some b ∧ a = lift (i+1) b.ty
  | .global key => ∃ e ∈ d.globals, e.name = key ∧ a = e.binding.ty
  | .univ l => a = .univ (l+1)
  | .pi _ b x y | .sigma b _ x y => ∃ l r, Judges d g x (.univ l) ∧
      Judges d (⟨b,x⟩::g) y (.univ r) ∧ a = .univ (max l r)
  | .lam k b x y => ∃ r, Judges d (⟨b,x⟩::g) y r ∧ a = .pi k b x r
  | .app f x => ∃ ty k b A B, Judges d g f ty ∧ View ty (.pi k b A B) ∧ a = UK2.subst [x] B
  | .pack s _ _ => a = s
  | .split x m _ => a = UK2.subst [x] m
  | .fam .. => a = .univ 0
  | .intro key j xs => ∃ f row, family d key = .ok f ∧ f.rows[j]? = some row ∧
      a = .fam key (row.result.map (UK2.subst xs.reverse))
  | .elim key _ m _ x => ∃ ty ix, Judges d g x ty ∧ View ty (.fam key ix) ∧ a = apps m (ix ++ [x])

private theorem origin {d g t a} (h : Judges d g t a) : ∃ b, Origin d g b t ∧ Join b a := by
  induction h using Judges.rec (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True) with
  | conv _ v ih => obtain ⟨_,l,r⟩ := ih; exact ⟨_,l,r.trans v.meaning⟩
  | var e => exact ⟨_,⟨_,e,rfl⟩,.refl _⟩
  | global h e => exact ⟨_,⟨_,List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h),e,rfl⟩,.refl _⟩
  | pi l r _ _ | sigma l r _ _ => exact ⟨_,⟨_,_,l,r,rfl⟩,.refl _⟩
  | lam _ r _ _ => exact ⟨_,⟨_,r,rfl⟩,.refl _⟩
  | app l r _ _ _ => exact ⟨_,⟨_,_,_,_,_,l,r,rfl⟩,.refl _⟩
  | intro l r _ _ => exact ⟨_,⟨_,_,l,r,rfl⟩,.refl _⟩
  | elim _ _ _ _ l r _ _ _ _ => exact ⟨_,⟨_,_,l,r,rfl⟩,.refl _⟩
  | univ | pack | split | fam => exact ⟨_,rfl,.refl _⟩
  | _ => trivial

theorem Join.levels {i j} (h : Join (.univ i) (.univ j)) : i = j := by
  have e := h.unique (by simp [normal]) (by simp [normal])
  exact Expr.univ.inj e

theorem uniqueByNames {d g t a b} (ok : UniqueNames d.globals)
    (j : Judges d g t a) (k : Judges d g t b) : Join a b := by
  induction j using Judges.rec (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ => True) generalizing b with
  | conv _ v ih => exact v.meaning.symm.trans (ih k)
  | var h =>
    obtain ⟨_,⟨_,e,rfl⟩,p⟩ := origin k
    cases h.symm.trans e; exact p
  | global h e =>
    obtain ⟨_,⟨_,m,f,rfl⟩,p⟩ := origin k
    cases ok _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h)) _ m (e.trans f.symm)
    exact p
  | univ | pack | split | fam => obtain ⟨_,e,p⟩ := origin k; simp only [Origin] at e; subst_vars; exact p
  | pi _ _ l r | sigma _ _ l r =>
    obtain ⟨_,⟨_,_,x,y,rfl⟩,p⟩ := origin k
    cases (l x).levels
    cases (r y).levels
    exact p
  | lam _ _ _ ih =>
    obtain ⟨_,⟨_,y,rfl⟩,p⟩ := origin k
    exact ((ih y).map (fun t => .pi _ _ _ t) (fun h => .pi (.same _) h)).trans p
  | app _ v _ ih _ =>
    obtain ⟨_,⟨_,_,_,_,_,l,r,rfl⟩,p⟩ := origin k
    have eq := (v.meaning.symm.trans ((ih l).trans r.meaning)).pi
    exact (eq.2.2.2.plugBoth _).trans p
  | intro f tag _ _ =>
    obtain ⟨_,⟨_,_,e,h,rfl⟩,p⟩ := origin k
    cases f.symm.trans e; cases tag.symm.trans h; exact p
  | elim _ _ _ _ _ v _ _ ih _ =>
    obtain ⟨_,⟨_,_,x,r,rfl⟩,p⟩ := origin k
    apply Join.trans _ p
    unfold apps
    rw [List.foldl_append,List.foldl_append]
    exact ((v.meaning.symm.trans ((ih x).trans r.meaning)).fam _).app (.refl _)
  | _ => trivial

theorem typeUnique {d g t a b} (ok : d.audit true = .ok ())
    (j : Judges d g t a) (k : Judges d g t b) : Join a b :=
  uniqueByNames (auditNames ok) j k

#print axioms typeUnique
end UK3
