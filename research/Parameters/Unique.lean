import research.Parameters.Subject
import research.UK3.Principal

/-! A term has one type, up to reduction. Names are looked up, so no condition
on the table is needed. -/
namespace Param
open UK2 UK3 Expr

-- The premises that fix the type of a term.
def Origin (d : Sig) (g : Ctx) (a : Expr) : Expr → Prop
  | .var i => ∃ b, g[i]? = some b ∧ a = lift (i+1) b.ty
  | .global key => ∃ c, d.hole? key = some c ∧ a = c.binding.ty
  | .univ l => a = .univ (l+1)
  | .pi _ b x y | .sigma b _ x y => ∃ l r, Types d g x (.univ l) ∧ Types d (⟨b,x⟩::g) y (.univ r) ∧ a = .univ (max l r)
  | .lam k b x y => ∃ r, Types d (⟨b,x⟩::g) y r ∧ a = .pi k b x r
  | .app f x => ∃ ty k b A B, Types d g f ty ∧ Join ty (.pi k b A B) ∧ a = UK2.subst [x] B
  | .pack s _ _ => a = s
  | .split x m _ => a = UK2.subst [x] m
  | .fam .. => a = .univ 0
  | .intro key j xs => ∃ f row, d.find key = some f ∧ f.shape.rows[j]? = some row ∧ a = .fam key (row.result.map (UK2.subst xs.reverse))
  | .elim key _ m _ x => ∃ ty ix, Types d g x ty ∧ Join ty (.fam key ix) ∧ a = apps m (ix ++ [x])

theorem Types.origin {d g t a} (h : Types d g t a) : ∃ b, Origin d g b t ∧ Join b a := by
  induction h using Types.rec (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ => True) (motive_4 := fun _ _ _ _ _ _ _ _ => True) with
  | conv _ v ih => obtain ⟨_,l,r⟩ := ih; exact ⟨_,l,r.trans v⟩
  | var e | global e => exact ⟨_,⟨_,e,rfl⟩,.refl _⟩
  | pi l r _ _ | sigma l r _ _ => exact ⟨_,⟨_,_,l,r,rfl⟩,.refl _⟩
  | lam _ r _ _ => exact ⟨_,⟨_,r,rfl⟩,.refl _⟩
  | app l r _ _ _ => exact ⟨_,⟨_,_,_,_,_,l,r,rfl⟩,.refl _⟩
  | intro l r _ _ => exact ⟨_,⟨_,_,l,r,rfl⟩,.refl _⟩
  | elim _ _ _ l r => exact ⟨_,⟨_,_,l,r,rfl⟩,.refl _⟩
  | univ | pack | split | fam => exact ⟨_,rfl,.refl _⟩
  | _ => trivial

theorem typeUnique {d g t a b} (j : Types d g t a) (k : Types d g t b) : Join a b := by
  induction j using Types.rec (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ _ _ => True) (motive_4 := fun _ _ _ _ _ _ _ _ => True) generalizing b with
  | conv _ v ih => exact v.symm.trans (ih k)
  | var h | global h => obtain ⟨_,⟨_,e,rfl⟩,p⟩ := k.origin; cases h.symm.trans e; exact p
  | univ | pack | split | fam => obtain ⟨_,e,p⟩ := k.origin; simp only [Origin] at e; subst_vars; exact p
  | pi _ _ l r | sigma _ _ l r =>
    obtain ⟨_,⟨_,_,x,y,rfl⟩,p⟩ := k.origin
    cases Join.levels (l x)
    cases Join.levels (r y)
    exact p
  | lam _ _ _ ih =>
    obtain ⟨_,⟨_,y,rfl⟩,p⟩ := k.origin
    exact ((ih y).map (fun t => .pi _ _ _ t) (fun h => .pi (.same _) h)).trans p
  | app _ v _ ih _ =>
    obtain ⟨_,⟨_,_,_,_,_,l,r,rfl⟩,p⟩ := k.origin
    exact ((v.symm.trans ((ih l).trans r)).pi.2.2.2.plugBoth _).trans p
  | intro f tag _ _ =>
    obtain ⟨_,⟨_,_,e,h,rfl⟩,p⟩ := k.origin
    cases f.symm.trans e; cases tag.symm.trans h; exact p
  | elim _ _ _ _ v _ _ _ _ ih =>
    obtain ⟨_,⟨_,_,x,r,rfl⟩,p⟩ := k.origin
    exact (Meet.apps ((Meet.of (v.symm.trans ((ih x).trans r))).2.append (.refl _)) _).trans p
  | _ => trivial

#print axioms typeUnique
end Param
