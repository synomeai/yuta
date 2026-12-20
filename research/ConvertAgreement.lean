import research.ConvertRules
import research.Conversion

namespace Yuta.Pilot.R4
open Expr Gate Gates

-- Calls on a raw lambda may have been chosen differently. Only the binder,
-- domain and recursive result layout have to agree after head conversion.
inductive Align : Expr → Expr → Prop where
  | same : Meet a b → Align a b
  | fn : Meet a (.pi k b dom t) → Meet a' (.pi l b dom u) →
      Align t u → Align a a'

variable {g : Ctx} {e a a' t u x y : Expr} {b b' : Binder} {d r : Bag} {k l : Usage}

theorem Align.change (v : Align t u) (p : Meet t x) (q : Meet u y) : Align x y := by
  cases v with
  | same h => exact .same (trans (sym p) (trans h q))
  | fn i j h => exact .fn (trans (sym p) i) (trans (sym q) j) h

theorem Align.sub (v : Align t u) (σ : Sub) : Align (subst σ t) (subst σ u) := by
  induction v generalizing σ with
  | same h => exact .same (stable h σ)
  | fn i j _ ih => exact .fn (stable i σ) (stable j σ) (ih (upSub σ))

theorem Align.ren (v : Align t u) (ρ : Ren) : Align (rename ρ t) (rename ρ u) := by
  induction v generalizing ρ with
  | same h => exact .same (renameMeet h ρ)
  | fn i j _ ih => exact .fn (renameMeet i ρ) (renameMeet j ρ) (ih (upRen ρ))

theorem Align.inv (v : Align (.pi k b a t) (.pi l b' a' u)) :
    b = b' ∧ a = a' ∧ Align t u := by
  cases v with
  | same h =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := piRigid h
    exact ⟨rfl,rfl,.same ⟨_,.refl,.refl⟩⟩
  | fn i j h =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := piRigid i
    obtain ⟨rfl,rfl,rfl,rfl⟩ := piRigid j
    exact ⟨rfl,rfl,h⟩

theorem Align.sortEq (v : Align (.sort i) (.sort j)) : i = j := by
  cases v with
  | same h => exact Expr.sort.inj (rigidMeet (by intro _ w; cases w) (by intro _ w; cases w) h)
  | fn i _ _ => cases rigidMeet (by intro _ w; cases w) (by intro _ w; cases w) i

theorem Align.sigmaEq (v : Align (.sigma b s a t) (.sigma b' s' a' u)) :
    b = b' ∧ s = s' ∧ a = a' ∧ t = u := by
  cases v with
  | same h => exact sigmaRigid h
  | fn i _ _ => cases rigidMeet (by intro _ w; cases w) (by intro _ w; cases w) i

def Last (g : Ctx) (e a : Expr) : Prop :=
  match e with
  | .sort v => a = .sort (next v)
  | .const _ => a = Gate.U
  | .var i => lookup g i = some a
  | .pi _ b s t => ∃ v w, Deriv g s (.sort v) [] ∧ Deriv ((b,s)::g) t (.sort w) [] ∧
      a = .sort (product v w)
  | .sigma b _ s t => ∃ v w, Deriv g s (.sort v) [] ∧ Deriv ((b,s)::g) t (.sort w) [] ∧
      a = .sort (sumSort v w)
  | .pair ann _ _ => a = ann
  | .unpack x y => ∃ b s u t d r, Deriv g x (.sigma b s u t) d ∧
      Deriv ((s,t)::(b,u)::g) y (liftTwo a) r
  | .lam b s t => ∃ k z d, Deriv ((b,s)::g) t z d ∧ a = .pi k b s z
  | .app f x => ∃ k b s t d, Deriv g f (.pi k b s t) d ∧ a = instantiate t x
  | _ => False


theorem lastRule (q : Deriv g e a d) : ∃ t, Last g e t ∧ Meet t a := by
  induction q with
  | conv _ _ _ w ih _ _ =>
    obtain ⟨_,v,p⟩ := ih
    exact ⟨_,v,trans p w⟩
  | perm _ _ ih => exact ih
  | sort | nat | pair => exact ⟨_,rfl,_,.refl,.refl⟩
  | var v => exact ⟨_,slotLookup v,_,.refl,.refl⟩
  | pi l _ r _ _ => exact ⟨_,⟨_,_,l,r,rfl⟩,_,.refl,.refl⟩
  | sigma l _ r _ _ _ => exact ⟨_,⟨_,_,l,r,rfl⟩,_,.refl,.refl⟩
  | unpack f _ h _ _ _ => exact ⟨_,⟨_,_,_,_,_,_,f,h⟩,_,.refl,.refl⟩
  | lam _ _ _ h _ _ _ _ => exact ⟨_,⟨_,_,_,h,rfl⟩,_,.refl,.refl⟩
  | app f _ _ _ _ _ => exact ⟨_,⟨_,_,_,_,_,f,rfl⟩,_,.refl,.refl⟩

theorem agreement (p : Deriv g e a d) (q : Deriv g e a' r) : Align a a' := by
  induction p generalizing a' r with
  | perm _ _ ih => exact ih q
  | conv _ _ _ w ih _ _ => exact (ih q).change w ⟨_,.refl,.refl⟩
  | sort | nat | pair =>
    obtain ⟨_,v,m⟩ := lastRule q
    simp only [Last] at v
    subst_vars
    exact .same m
  | var l =>
    obtain ⟨_,v,m⟩ := lastRule q
    simp only [Last,slotLookup l, Option.some.injEq] at v
    subst_vars
    exact .same m
  | pi _ _ _ f g =>
    obtain ⟨_,⟨_,_,v,w,rfl⟩,m⟩ := lastRule q
    cases (f v).sortEq
    cases (g w).sortEq
    exact .same m
  | sigma _ _ _ _ f g =>
    obtain ⟨_,⟨_,_,v,w,rfl⟩,m⟩ := lastRule q
    cases (f v).sortEq
    cases (g w).sortEq
    exact .same m
  | unpack _ _ _ ix _ ie =>
    obtain ⟨_,⟨_,_,_,_,_,_,v,w⟩,m⟩ := lastRule q
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (ix v).sigmaEq
    have z := (ie w).ren (fun i => i - 2)
    rw [lowerTwo,lowerTwo] at z
    exact z.change ⟨_,.refl,.refl⟩ m
  | lam _ _ _ _ _ _ _ ih =>
    obtain ⟨_,⟨_,_,_,v,rfl⟩,m⟩ := lastRule q
    exact .fn ⟨_,.refl,.refl⟩ (sym m) (ih v)
  | app _ _ _ _ ih _ =>
    obtain ⟨_,⟨_,_,_,_,_,v,rfl⟩,m⟩ := lastRule q
    exact ((ih v).inv.2.2.sub _).change ⟨_,.refl,.refl⟩ m

theorem binderUnique (p : Deriv g e (.pi k b a t) d) (q : Deriv g e (.pi l b' a' u) r) :
    b = b' := (agreement p q).inv.1

-- Read the layout from any derivation of the package, even if the
-- elimination used a different conversion chain.
theorem unpackOnce (pkg : Deriv g x (.sigma b s a t) d)
    (v : Deriv g (.unpack x e) u r) :
    (b.usage = .linear → uses e 1 = 1) ∧ (s.usage = .linear → uses e 0 = 1) := by
  generalize eq : Expr.unpack x e = z at v
  induction v generalizing d <;> cases eq
  case perm _ _ ih => exact ih pkg rfl
  case conv ih => exact ih pkg rfl
  case unpack _ _ p _ body _ =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (agreement pkg p).sigmaEq
    constructor
    · intro h
      have count := countUses body (.there .here) h
      rw [← count,countInside]
      simp [inside,charge,h,List.count_eq_zero_of_not_mem]
    · intro h
      have count := countUses body .here h
      rw [← count]
      simp [inside,charge,h,List.count_eq_zero_of_not_mem]

end Yuta.Pilot.R4
