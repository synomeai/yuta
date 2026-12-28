import Yuta.Kernel.UK3.Signature
import Yuta.Kernel.UK3.Meaning
import Yuta.Kernel.UK2.Normalization
import Yuta.Kernel.UK3.Reduction

namespace UK3
open UK2

def UniqueNames (es : List Entry) := ∀ e ∈ es, ∀ f ∈ es, e.name = f.name → e = f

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
  have e := h.unique (allowGlobals := false) (by simp [normal]) (by simp [normal])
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

end UK3
