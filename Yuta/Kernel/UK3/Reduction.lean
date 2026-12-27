import Yuta.Kernel.UK3.Inversion
import Yuta.Kernel.UK3.Transport
namespace UK3
open UK2
variable {d : Env} {g : Ctx} {key : String} {m m' : Expr}

theorem growLayout {fs bits s t} (a : grow key m s fs bits = .ok t)
    (r : Branch) (len : s.ctx.length = r.ctx.length) (eq : s.originals = r.originals) (w : Expr) :
    ∃ u, grow key w r fs bits = .ok u ∧ t.ctx.length = u.ctx.length ∧ t.originals = u.originals := by
  induction fs generalizing bits s r with
  | nil =>
    cases bits with
    | nil => rw [grow] at a; cases a; exact ⟨_,by rw [grow],len,eq⟩
    | cons => simp [grow,throw] at a
  | cons f fs ih =>
    cases bits with
    | nil => simp [grow,throw] at a
    | cons z zs =>
      cases z with
      | false =>
        rw [grow] at a ⊢
        exact ih a _ (by simp [Branch.push,len]) (by simp [Branch.push,eq])
      | true =>
        cases f with
        | stored => rw [grow] at a; contradiction
        | child =>
          rw [grow] at a ⊢
          exact ih a _ (by simp [Branch.push,Binder.descend,len]) (by simp [Branch.push,Binder.descend,eq])

theorem scopeAny {row bits s} (h : branchScope key row bits m = .ok s) (w : Expr) :
    ∃ r, branchScope key row bits w = .ok r := by
  unfold branchScope buildScope at *
  rw [bindOK] at h
  obtain ⟨_,a,b⟩ := h
  obtain ⟨r,e,l,v⟩ := growLayout a {} rfl rfl w
  refine ⟨r,bindOK.mpr ⟨_,e,?_⟩⟩
  simp only at b ⊢
  split at b
  · rename_i ok; rw [← l,← v,ite_eq_left ok]; rfl
  · contradiction

theorem scopePar {row bits s} (loc : LocalRow key row) (h : branchScope key row bits m = .ok s)
    (p : Par m m') (j) : ∃ r, branchScope key row bits m' = .ok r ∧
      Par (s.expected key j row m) (r.expected key j row m') := by
  obtain ⟨w,e⟩ := scopeAny h (.var 0)
  obtain ⟨v,a,b⟩ := loc.2.2 _ _ _ e (plug [m]) j
  obtain ⟨r,c,f⟩ := loc.2.2 _ _ _ e (plug [m']) j
  simp only [runVar] at a b c f
  change branchScope key row bits m = .ok v at a
  rw [h] at a; cases a
  refine ⟨r,c,?_⟩
  have k := (Par.same (w.expected key j row (.var 0))).inst (.cons p .nil)
  rw [← runPlug,← runPlug,b,f] at k
  exact k

inductive CasePar : Cases → Cases → Prop where
  | nil : CasePar [] []
  | cons : Par a b → CasePar xs ys → CasePar ((z,r,a)::xs) ((z,r,b)::ys)

theorem zipPar {xs ys} (h : Pars xs ys) (rs : List (Row × Nat)) (p : Routes) :
    CasePar (rs.zip (p.zip xs)) (rs.zip (p.zip ys)) := by
  induction xs generalizing ys rs p with
  | nil => cases h; simp; exact .nil
  | cons _ _ ih =>
    cases h with
    | cons a b =>
      cases rs <;> cases p <;> try exact .nil
      exact .cons a (ih b _ _)

theorem Judges.cast {t a b} (j : Judges d g t a) (h : Join a b) : Judges d g t b :=
  .conv j (.joined h)

theorem Pars.results {xs ys} (p : Pars xs ys) (ls : List Expr) :
    Pars (ls.map (UK2.subst xs.reverse)) (ls.map (UK2.subst ys.reverse)) := by
  induction ls with
  | nil => exact .nil
  | cons a _ rec => exact .cons ((Par.same a).inst p.reverse) rec

end UK3
