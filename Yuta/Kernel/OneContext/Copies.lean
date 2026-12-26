import Yuta.Kernel.Parameters.Renaming

/-! Which types have values that may be copied, when some variables are marked. -/
namespace OneContext
open UK2 UK3 Expr
open Param (Sig Decl)
open YutaUsage (Mode)

/-- What is known of the variables under a binder. -/
def under (m : Mode) (free : Nat → Bool) : Nat → Bool
  | 0 => m == .copied
  | i+1 => free i

/-- May values of this type be copied? A term that gives types answers
for the types that it gives. `free i` says that variable `i` is marked. -/
def copies (d : Sig) (free : Nat → Bool) : Expr → Bool
  | .univ _ | .pi .many .. => true
  | .var i => free i
  | .app f _ => copies d free f
  | .lam _ _ _ t => copies d (under .index free) t
  | .fam k xs => match (d.find k).bind Decl.share with
    | some ps => ps.all fun i => if h : i < xs.length then copies d free xs[i] else false
    | none => false
  | .sigma b c a e => (!b.consumes || copies d free a) && (!c.consumes || copies d (under b free) e)
  | _ => false
termination_by t => sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (List.getElem_mem h); simp_wf; omega)

def Copyable (d : Sig) (free : Nat → Bool) (a : Expr) := ∃ n, Star a n ∧ copies d free n = true

def IsLam (t : Expr) := ∃ k b a e, t = .lam k b a e

/-- A head that never becomes a `λ` stays the head. -/
theorem starHead {f x m} (p : Star (.app f x) m) (no : ∀ f', Star f f' → ¬ IsLam f') :
    ∃ f' x', m = .app f' x' ∧ Star f f' ∧ Star x x' := by
  generalize e : Expr.app f x = s at p
  induction p generalizing f x with
  | refl => exact ⟨_,_,e.symm,.refl,.refl⟩
  | cons q _ ih =>
    subst e
    cases q with
    | app u v =>
      obtain ⟨_,_,r,p,q⟩ := ih (fun f' h => no f' (.cons u h)) rfl
      exact ⟨_,_,r,.cons u p,.cons v q⟩
    | beta => exact absurd ⟨_,_,_,_,rfl⟩ (no _ .refl)

variable {d : Sig}

/-- A substitution that puts marked variables for marked variables. -/
def Fixes (s : Sub) (free free' : Nat → Bool) := ∀ i, free i = true → ∃ j, s i = .var j ∧ free' j = true

theorem Fixes.up {s free free'} (w : Fixes s free free') (m : Mode) : Fixes (UK3.up s) (under m free) (under m free') := by
  intro i h
  cases i with
  | zero => exact ⟨0,rfl,h⟩
  | succ i => obtain ⟨j,e,m⟩ := w i h; exact ⟨j+1,by simp [UK3.up,e,lift,mapVars],m⟩

def Renaming (s : Sub) := ∀ i, ∃ j, s i = .var j

theorem Renaming.up {s} (r : Renaming s) : Renaming (UK3.up s) := by
  intro i
  cases i with
  | zero => exact ⟨0,rfl⟩
  | succ i => obtain ⟨j,e⟩ := r i; exact ⟨j+1,by simp [UK3.up,e,lift,mapVars]⟩

theorem shiftRenaming (k) : Renaming (fun i => .var (i+k)) := fun i => ⟨i+k,rfl⟩

/-! ## Parallel reduction -/

/-- Every required position has to exist, even in a malformed application. -/
private theorem famCopies {free free' k xs ys} (h : copies d free (.fam k xs) = true)
    (one : ∀ (i : Nat) x, xs[i]? = some x → copies d free x = true →
      ∃ y, ys[i]? = some y ∧ copies d free' y = true) : copies d free' (.fam k ys) = true := by
  rw [copies] at h ⊢
  split at h
  · simp only [List.all_eq_true] at h ⊢
    intro i mem
    have z := h i mem
    split at z
    · rename_i l
      obtain ⟨y,e,c⟩ := one i _ (List.getElem?_eq_getElem l) z
      obtain ⟨l',rfl⟩ := List.getElem?_eq_some_iff.mp e
      rw [dite_eq_left l']; exact c
    · contradiction
  · contradiction

/-- A marked variable stays marked. In particular, β may replace the unmarked
variable at zero by any argument, even one without a type. -/
theorem copiesFixed {d free free' t s} (h : copies d free t = true) (w : Fixes s free free') :
    copies d free' (run s t) = true := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ x ∈ xs, ∀ {free free' s},
      copies d free x = true → Fixes s free free' → copies d free' (run s x) = true) generalizing free free' s with
  | var i =>
    rw [copies] at h
    obtain ⟨j,e,g⟩ := w i h
    rw [runVar,e,copies]; exact g
  | univ => rw [runUniv,copies]
  | pi k => cases k with
    | many => rw [runPi,copies]
    | once => rw [copies] at h <;> first | contradiction | (intros; rename_i q; cases q)
  | lam _ _ _ _ _ ih => rw [copies] at h; rw [runLam,copies]; exact ih h (w.up _)
  | app _ _ ih _ => rw [copies] at h; rw [runApp,copies]; exact ih h w
  | sigma _ _ _ _ x y =>
    rw [copies] at h; rw [runSigma,copies]
    simp only [Bool.and_eq_true,Bool.or_eq_true] at h ⊢
    exact ⟨h.1.imp_right fun c => x c w,h.2.imp_right fun c => y c (w.up _)⟩
  | fam k xs ih =>
    rw [runFam]
    exact famCopies h fun i x e c => ⟨_,by rw [List.getElem?_map,e]; rfl,ih x (List.mem_of_getElem? e) c w⟩
  | nil => rename_i m _ _ _ _ _; cases m
  | cons _ _ a b =>
    rename_i x m _ _ _ h w
    rcases List.mem_cons.mp m with rfl | m
    · exact a h w
    · exact b x m h w
  | _ => rw [copies] at h <;> first | contradiction | (intros; contradiction)

theorem copiesPar {d free t u} (h : copies d free t = true) (p : Par t u) : copies d free u = true := by
  induction p using Par.rec (motive_2 := fun xs ys _ => ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y →
      ∀ {free}, copies d free x = true → copies d free y = true) generalizing free with
  | univ | var => exact h
  | @pi _ _ _ _ k => cases k with
    | many => rw [copies]
    | once => rw [copies] at h <;> first | contradiction | (intros; rename_i q; cases q)
  | lam _ _ _ ih | app _ _ ih _ => rw [copies] at h ⊢; exact ih h
  | sigma _ _ x y =>
    rw [copies] at h ⊢
    simp only [Bool.and_eq_true,Bool.or_eq_true] at h ⊢
    exact ⟨h.1.imp_right fun c => x c,h.2.imp_right fun c => y c⟩
  | beta _ _ ih _ =>
    rw [copies,copies] at h
    rw [← runPlug]
    refine copiesFixed (ih h) fun i g => ?_
    cases i with
    | zero => cases g
    | succ i => exact ⟨i,by simp [plug],g⟩
  | fam p ih =>
    refine famCopies h fun i x e c => ?_
    obtain ⟨y,f,_⟩ := p.get e
    exact ⟨y,f,ih i x y e f c⟩
  | nil => rename_i i x y e _ _ _; simp at e
  | cons _ _ a b =>
    rename_i i x y e f free h
    cases i with
    | zero => simp at e f; subst_vars; exact a h
    | succ i => exact b i x y e f h
  | _ => rw [copies] at h <;> first | contradiction | (intros; contradiction)

theorem copiesStar {d free t u} (h : copies d free t = true) (p : Star t u) : copies d free u = true := by
  induction p with
  | refl => exact h
  | cons p _ ih => exact ih (copiesPar h p)

/-! ## Substitution -/

variable {free free' : Nat → Bool} {s : Sub}

/-- Marked variables for types that can be copied. -/
def Images (d : Sig) (s : Sub) (free free' : Nat → Bool) := ∀ i, free i = true → Copyable d free' (s i)

theorem Copyable.lift {a} (h : Copyable d free a) (m : Mode) : Copyable d (under m free) (lift 1 a) := by
  obtain ⟨n,p,c⟩ := h
  refine ⟨_,p.map (UK2.lift 1) fun q => q.shifted 1,?_⟩
  rw [← runShift]
  exact copiesFixed c fun i h => ⟨i+1,rfl,h⟩

theorem Images.up (w : Images d s free free') (m : Mode) : Images d (UK3.up s) (under m free) (under m free') := by
  intro i h
  cases i with
  | zero => exact ⟨_,.refl,by rw [UK3.up,copies]; exact h⟩
  | succ i => exact (w i h).lift m

/-- Choose a reduct for each child, leaving unchecked children alone if
necessary. No normalization of a substitution or its images is required. -/
theorem copiesRun {t} (w : Images d s free free') :
    ∃ m, Star (run s t) m ∧ (copies d free t = true → copies d free' m = true) := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ {s free free'}, Images d s free free' →
      ∃ ys, Compute.Stars (xs.map (run s)) ys ∧ ∀ (i : Nat) x, xs[i]? = some x → copies d free x = true →
        ∃ y, ys[i]? = some y ∧ copies d free' y = true) generalizing s free free' with
  | var i =>
    rw [runVar,copies]
    by_cases h : free i = true
    · obtain ⟨m,p,c⟩ := w i h; exact ⟨m,p,fun _ => c⟩
    · exact ⟨_,.refl,fun c => absurd c h⟩
  | univ => exact ⟨_,.refl,by rw [runUniv,copies,copies]; exact id⟩
  | pi k =>
    refine ⟨_,.refl,?_⟩
    rw [runPi]; cases k <;> simp [copies]
  | lam k b a t _ ih =>
    obtain ⟨m,p,c⟩ := ih (w.up .index)
    rw [runLam]
    exact ⟨_,p.map (.lam k b (run s a)) (fun q => .lam (.same _) q),by rw [copies,copies]; exact c⟩
  | app f x ih _ =>
    obtain ⟨m,p,c⟩ := ih w
    rw [runApp]
    exact ⟨_,Compute.starApp p .refl,by rw [copies,copies]; exact c⟩
  | sigma b c a t x y =>
    obtain ⟨A,p,l⟩ := x w
    obtain ⟨T,q,r⟩ := y (w.up b)
    rw [runSigma]
    refine ⟨_,(p.map (.sigma b c · (run (up s) t)) (fun u => .sigma u (.same _))).trans
      (q.map (.sigma b c A) (fun u => .sigma (.same _) u)),?_⟩
    rw [copies,copies]
    simp only [Bool.and_eq_true,Bool.or_eq_true]
    exact fun h => ⟨h.1.imp_right l,h.2.imp_right r⟩
  | fam k xs ih =>
    obtain ⟨ys,p,c⟩ := ih w
    rw [runFam]
    exact ⟨_,p.under (.fam k) (fun q => .fam q),fun h => famCopies h c⟩
  | nil => exact ⟨[],.nil,by simp⟩
  | cons _ _ a b =>
    rename_i s free free' w
    obtain ⟨y,p,c⟩ := a w
    obtain ⟨ys,q,r⟩ := b w
    refine ⟨_,.cons p q,?_⟩
    intro i x e h
    cases i with
    | zero => cases e; exact ⟨_,rfl,c h⟩
    | succ i => exact r i x e h
  | _ => exact ⟨_,.refl,by intro h; rw [copies] at h <;> first | contradiction | (intros; contradiction)⟩

theorem Copyable.sub {a} (h : Copyable d free a) (w : Images d s free free') : Copyable d free' (run s a) := by
  obtain ⟨n,p,c⟩ := h
  obtain ⟨m,q,r⟩ := copiesRun (t := n) w
  exact ⟨m,(p.map (run s) fun u => u.sub fun _ => .same _).trans q,r c⟩

theorem Copyable.join {a b} (h : Copyable d free a) (p : Join a b) : Copyable d free b := by
  obtain ⟨_,q,c⟩ := h
  obtain ⟨m,r,s⟩ := q.join.symm.trans p
  exact ⟨m,s,copiesStar c r⟩

theorem Copyable.step {a b} (h : Copyable d free a) (p : Star a b) : Copyable d free b := h.join p.join

/-- More families known and more variables marked. -/
theorem copiesMore {d d' : Sig} (w : ∀ k s, (d.find k).bind Decl.share = some s → (d'.find k).bind Decl.share = some s) (t : Expr) :
    ∀ {free free' : Nat → Bool}, (∀ i, free i = true → free' i = true) → copies d free t = true → copies d' free' t = true := by
  have up : ∀ {m} {free free' : Nat → Bool}, (∀ i, free i = true → free' i = true) → ∀ i, under m free i = true → under m free' i = true := by
    intro m f f' h i e; cases i with
    | zero => exact e
    | succ i => exact h i e
  induction t using Expr.rec (motive_2 := fun xs => ∀ x ∈ xs, ∀ {free free' : Nat → Bool}, (∀ i, free i = true → free' i = true) →
      copies d free x = true → copies d' free' x = true) with
  | univ => intro _ _ _ _; rw [copies]
  | var i => intro _ _ m h; rw [copies] at h ⊢; exact m i h
  | pi k => intro _ _ _ h; cases k with
    | many => rw [copies]
    | once => rw [copies] at h <;> first | contradiction | (intros; rename_i q; cases q)
  | lam _ _ _ _ _ ih => intro _ _ m h; rw [copies] at h ⊢; exact ih (up m) h
  | app _ _ ih _ => intro _ _ m h; rw [copies] at h ⊢; exact ih m h
  | sigma b c a e x y =>
    intro _ _ m h; rw [copies] at h ⊢
    simp only [Bool.and_eq_true,Bool.or_eq_true] at h ⊢
    exact ⟨h.1.imp_right (x m),h.2.imp_right (y (up m))⟩
  | fam k xs ih =>
    intro _ _ m h; rw [copies] at h ⊢
    split at h
    · rename_i s e
      rw [w k s e]
      simp only [List.all_eq_true] at h ⊢
      intro i mem
      have z := h i mem
      split at z
      · rename_i l; rw [dite_eq_left l]; exact ih _ (List.getElem_mem l) m z
      · contradiction
    · contradiction
  | nil => rename_i m _ _ _ _; cases m
  | cons x xs a b =>
    rename_i y m _ _ n h
    rcases List.mem_cons.mp m with rfl | m
    · exact a n h
    · exact b y m n h
  | _ => intro _ _ _ h; rw [copies] at h <;> first | contradiction | (intros; contradiction)

theorem Copyable.more {d d' : Sig} {free free' a} (w : ∀ k s, (d.find k).bind Decl.share = some s → (d'.find k).bind Decl.share = some s)
    (m : ∀ i, free i = true → free' i = true) (h : Copyable d free a) : Copyable d' free' a := by
  obtain ⟨n,p,c⟩ := h; exact ⟨n,p,copiesMore w n m c⟩

end OneContext
