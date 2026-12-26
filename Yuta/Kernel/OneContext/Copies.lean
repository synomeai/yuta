import Yuta.Kernel.Parameters.Renaming

/-! Which types have values that may be copied, when some variables are marked. -/
namespace OneContext
open UK2 UK3 Expr
open Param (Sig Decl Meet)
open YutaUsage (Mode)
open UK3.Compute (settled)

/-- What is known of the variables under a binder. -/
def under (m : Mode) (free : Nat → Bool) : Nat → Bool
  | 0 => m == .copied
  | i+1 => free i

/-- May values of this normal type be copied? A term that gives types answers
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

def Copyable (d : Sig) (free : Nat → Bool) (a : Expr) := ∃ n, Star a n ∧ settled n = true ∧ copies d free n = true

def IsLam (t : Expr) := ∃ k b a e, t = .lam k b a e

theorem starLam {k b a t u} (p : Star (.lam k b a t) u) : ∃ a' t', u = .lam k b a' t' ∧ Star a a' ∧ Star t t' := by
  generalize e : Expr.lam k b a t = s at p
  induction p generalizing a t with
  | refl => exact ⟨_,_,e.symm,.refl,.refl⟩
  | cons q _ ih =>
    subst e
    cases q with
    | lam x y => obtain ⟨_,_,r,p,q⟩ := ih rfl; exact ⟨_,_,r,.cons x p,.cons y q⟩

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

theorem settledApp {f x} (h : settled (.app f x) = true) : ¬ IsLam f ∧ settled f = true ∧ settled x = true := by
  simp only [settled,Bool.and_eq_true] at h
  refine ⟨?_,h.1.2,h.2⟩
  rintro ⟨_,_,_,_,rfl⟩
  simp [UK2.step] at h

theorem appSettled {f x} (h : ¬ IsLam f) (a : settled f = true) (b : settled x = true) : settled (.app f x) = true := by
  simp only [settled,Bool.and_eq_true]
  refine ⟨⟨?_,a⟩,b⟩
  cases f <;> first | rfl | exact absurd ⟨_,_,_,_,rfl⟩ h

variable {d : Sig}

/-- A substitution that puts marked variables for marked variables. -/
def Fixes (s : Sub) (free free' : Nat → Bool) := ∀ i, free i = true → ∃ j, s i = .var j ∧ free' j = true

theorem Fixes.up {s free free'} (w : Fixes s free free') (m : Mode) : Fixes (UK3.up s) (under m free) (under m free') := by
  intro i h
  cases i with
  | zero => exact ⟨0,rfl,h⟩
  | succ i => obtain ⟨j,e,m⟩ := w i h; exact ⟨j+1,by simp [UK3.up,e,lift,mapVars],m⟩

theorem noLam {t free free' s} (st : settled t = true) (h : copies d free t = true) (w : Fixes s free free')
    (no : ¬ IsLam t) : ∀ {m}, Star (run s t) m → ¬ IsLam m := by
  induction t using Expr.rec (motive_2 := fun _ => True) with
  | nil | cons => trivial
  | var i =>
    intro m p
    rw [copies] at h
    obtain ⟨j,e,_⟩ := w i h
    rw [runVar,e] at p; rw [Param.starVar p]
    rintro ⟨_,_,_,_,e⟩; cases e
  | univ => intro m p; rw [runUniv] at p; rw [Param.starUniv p]; rintro ⟨_,_,_,_,e⟩; cases e
  | pi => intro m p; rw [runPi] at p; obtain ⟨_,_,rfl,_⟩ := p.pi; rintro ⟨_,_,_,_,e⟩; cases e
  | sigma => intro m p; rw [runSigma] at p; obtain ⟨_,_,rfl,_⟩ := p.sigma; rintro ⟨_,_,_,_,e⟩; cases e
  | fam => intro m p; rw [runFam] at p; obtain ⟨_,rfl,_⟩ := Param.starFam p; rintro ⟨_,_,_,_,e⟩; cases e
  | lam => exact absurd ⟨_,_,_,_,rfl⟩ no
  | app f x ihf _ =>
    intro m p
    rw [copies] at h
    obtain ⟨nf,sf,_⟩ := settledApp st
    rw [runApp] at p
    obtain ⟨_,_,rfl,_⟩ := starHead p fun _ q => ihf sf h nf q
    rintro ⟨_,_,_,_,e⟩; cases e
  | _ => rw [copies] at h <;> first | contradiction | (intros; contradiction)

theorem listSettled {xs : List Expr} (h : (xs.map settled).all id = true) : ∀ x ∈ xs, settled x = true := by
  simpa [List.all_eq_true] using h


/-! ## Renaming keeps a term settled -/

def Renaming (s : Sub) := ∀ i, ∃ j, s i = .var j

theorem Renaming.up {s} (r : Renaming s) : Renaming (UK3.up s) := by
  intro i
  cases i with
  | zero => exact ⟨0,rfl⟩
  | succ i => obtain ⟨j,e⟩ := r i; exact ⟨j+1,by simp [UK3.up,e,lift,mapVars]⟩

theorem shiftRenaming (k) : Renaming (fun i => .var (i+k)) := fun i => ⟨i+k,rfl⟩

theorem stepRenamed {s} (r : Renaming s) (t : Expr) : (step (run s t)).isNone = (step t).isNone := by
  cases t with
  | var i => obtain ⟨j,e⟩ := r i; rw [runVar,e]; rfl
  | app f x =>
    rw [runApp]
    cases f with
    | var i => obtain ⟨j,e⟩ := r i; rw [runVar,e]; rfl
    | _ => simp only [runUniv,runGlobal,runPi,runSigma,runLam,runApp,runPack,runSplit,runIntro,runFam,runElim]; rfl
  | split x m t =>
    rw [runSplit]
    cases x with
    | var i => obtain ⟨j,e⟩ := r i; rw [runVar,e]; rfl
    | _ => simp only [runUniv,runGlobal,runPi,runSigma,runLam,runApp,runPack,runSplit,runIntro,runFam,runElim]; rfl
  | elim k p m bs x =>
    rw [runElim]
    cases x with
    | var i => obtain ⟨j,e⟩ := r i; rw [runVar,e]; rfl
    | intro k' j xs =>
      rw [runIntro]
      simp only [step,List.getElem?_map]
      cases k == k' with
      | false => rfl
      | true =>
        cases bs[j]? with
        | none => rfl
        | some a =>
          cases p[j]? with
          | none => rfl
          | some q =>
            simp only [Option.map_some,List.length_map]
            by_cases l : q.length = xs.length <;> simp [guard,l] <;> rfl
    | _ => simp only [runUniv,runGlobal,runPi,runSigma,runLam,runApp,runPack,runSplit,runFam,runElim]; rfl
  | _ => simp only [runUniv,runGlobal,runPi,runSigma,runLam,runPack,runIntro,runFam,step]

theorem settledRenamed {t s} (r : Renaming s) : settled (run s t) = settled t := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ {s}, Renaming s → (xs.map (run s)).map settled = xs.map settled) generalizing s with
  | var i => obtain ⟨j,e⟩ := r i; rw [runVar,e]; simp only [settled]
  | univ => rw [runUniv]
  | global => rw [runGlobal]
  | pi _ _ _ _ a b | lam _ _ _ _ a b | sigma _ _ _ _ a b =>
    simp only [runPi,runLam,runSigma,settled,a r,b r.up]
  | app f x a b =>
    have h := stepRenamed r (.app f x)
    rw [runApp] at h ⊢
    simp only [settled,a r,b r,h]
  | pack _ _ _ a b c => simp only [runPack,settled,a r,b r,c r]
  | split x m t a b c =>
    have h := stepRenamed r (.split x m t)
    rw [runSplit] at h ⊢
    simp only [settled,a r,b r.up,c r.up.up,h]
  | fam _ _ a | intro _ _ _ a => simp only [runFam,runIntro,settled,a r]
  | elim k p m bs x a b c =>
    have h := stepRenamed r (.elim k p m bs x)
    rw [runElim] at h ⊢
    simp only [settled,a r,b r,c r,h]
  | nil => rfl
  | cons _ _ a b => rename_i r; simp only [List.map_cons,a r,b r]

/-! ## Substitution -/

theorem starTo {a n m} (p : Star a n) (q : Star a m) (s : settled m = true) : Star n m := by
  obtain ⟨_,u,v⟩ := confluence p q
  exact Compute.starSettled v s ▸ u

section
variable {free free' : Nat → Bool} {s : Sub}

theorem famCopies {k} {xs ys : List Expr} (h : copies d free (.fam k xs) = true) (meet : Meet xs' ys) (len : xs'.length = xs.length)
    (one : ∀ i (l : i < xs.length) (l' : i < ys.length), copies d free xs[i] = true → copies d free' ys[i] = true) :
    copies d free' (.fam k ys) = true := by
  rw [copies] at h ⊢
  split at h
  · rename_i ps _
    simp only [List.all_eq_true] at h ⊢
    intro i mem
    have z := h i mem
    split at z
    · rename_i l
      have l' : i < ys.length := by rw [← meet.size,len]; exact l
      rw [dite_eq_left l']
      exact one i l l' z
    · contradiction
  · contradiction

/-- Marked variables for marked variables. -/
theorem copiesFixed {t} (st : settled t = true) (h : copies d free t = true) (w : Fixes s free free') :
    ∀ {m}, Star (run s t) m → settled m = true → copies d free' m = true := by
  suffices ∀ n t free free' s, sizeOf t ≤ n → settled t = true → copies d free t = true → Fixes s free free' →
    ∀ m, Star (run s t) m → settled m = true → copies d free' m = true from fun {m} => this _ t free free' s (Nat.le_refl _) st h w m
  clear st h w
  intro n
  induction n with
  | zero => intro t _ _ _ le; cases t <;> simp at le
  | succ n ih =>
    intro t free free' s le st h w m p sm
    cases t with
    | univ => rw [runUniv] at p; rw [Param.starUniv p,copies]
    | var i =>
      rw [copies] at h
      obtain ⟨j,e,g⟩ := w i h
      rw [runVar,e] at p; rw [Param.starVar p,copies]; exact g
    | pi k b a t =>
      cases k with
      | many => rw [runPi] at p; obtain ⟨_,_,rfl,_,_⟩ := p.pi; rw [copies]
      | once => rw [copies] at h <;> first | contradiction | (intros; rename_i q; cases q)
    | lam k b a t =>
      rw [runLam] at p
      obtain ⟨_,_,rfl,_,q⟩ := starLam p
      rw [copies] at h ⊢
      simp only [settled,Bool.and_eq_true] at st sm
      simp only [Expr.lam.sizeOf_spec] at le
      exact ih t _ _ _ (by omega) st.2 h (w.up _) _ q sm.2
    | sigma b c a t =>
      rw [runSigma] at p
      obtain ⟨_,_,rfl,x,y⟩ := p.sigma
      rw [copies] at h ⊢
      simp only [settled,Bool.and_eq_true] at st sm
      simp only [Expr.sigma.sizeOf_spec] at le
      simp only [Bool.and_eq_true,Bool.or_eq_true] at h ⊢
      exact ⟨h.1.imp_right fun h => ih a _ _ _ (by omega) st.1 h w _ x sm.1,
        h.2.imp_right fun h => ih t _ _ _ (by omega) st.2 h (w.up _) _ y sm.2⟩
    | app f x =>
      rw [runApp] at p
      obtain ⟨nf,sf,_⟩ := settledApp st
      rw [copies] at h
      obtain ⟨_,_,rfl,q,_⟩ := starHead p fun _ q => noLam sf h w nf q
      rw [copies]
      simp only [Expr.app.sizeOf_spec] at le
      exact ih f _ _ _ (by omega) sf h w _ q (settledApp sm).2.1
    | fam k xs =>
      rw [runFam] at p
      obtain ⟨ys,rfl,meet⟩ := Param.starFam p
      simp only [settled] at st sm
      refine famCopies h meet (by simp) fun i l l' z => ?_
      obtain ⟨y,e,j⟩ := Param.meetAt meet (i := i) (x := run s xs[i]) (by simp [l])
      rw [List.getElem?_eq_getElem l'] at e; cases e
      have sy := listSettled sm _ (List.getElem_mem l')
      refine ih xs[i] _ _ _ ?_ (listSettled st _ (List.getElem_mem l)) z w _ (Param.starOf j sy) sy
      have := List.sizeOf_lt_of_mem (List.getElem_mem l)
      simp only [Expr.fam.sizeOf_spec] at le; omega
    | _ => rw [copies] at h <;> first | contradiction | (intros; contradiction)

/-- Marked variables for types that can be copied. -/
def Images (d : Sig) (s : Sub) (free free' : Nat → Bool) := ∀ i, free i = true → Copyable d free' (s i)

theorem Copyable.lift {a} (h : Copyable d free a) (m : Mode) : Copyable d (under m free) (lift 1 a) := by
  obtain ⟨n,p,st,c⟩ := h
  have st' : settled (UK2.lift 1 n) = true := by rw [← runShift]; rw [settledRenamed (shiftRenaming 1)]; exact st
  refine ⟨UK2.lift 1 n,p.map (UK2.lift 1) fun q => q.shifted 1,st',?_⟩
  exact copiesFixed (s := fun i => .var (i+1)) st c (fun i h => ⟨i+1,rfl,h⟩) (by rw [runShift]; exact .refl) st'

theorem Images.up (w : Images d s free free') (m : Mode) : Images d (UK3.up s) (under m free) (under m free') := by
  intro i h
  cases i with
  | zero => exact ⟨_,.refl,by simp only [UK3.up,settled],by rw [UK3.up,copies]; exact h⟩
  | succ i => exact (w i h).lift m

theorem copiesRun {t} (st : settled t = true) (h : copies d free t = true) (w : Images d s free free') (sn : SN (run s t)) :
    ∀ {m}, Star (run s t) m → settled m = true → copies d free' m = true := by
  suffices ∀ n t free free' s, sizeOf t ≤ n → settled t = true → copies d free t = true → Images d s free free' → SN (run s t) →
    ∀ m, Star (run s t) m → settled m = true → copies d free' m = true from fun {m} => this _ t free free' s (Nat.le_refl _) st h w sn m
  clear st h w sn
  intro n
  induction n with
  | zero => intro t _ _ _ le; cases t <;> simp at le
  | succ n ih =>
    intro t free free' s le st h w sn m p sm
    cases t with
    | univ => rw [runUniv] at p; rw [Param.starUniv p,copies]
    | var i =>
      rw [copies] at h
      obtain ⟨n,q,sn',c⟩ := w i h
      rw [runVar] at p
      rw [← Compute.starSettled (starTo p q sn') sm] at c
      exact c
    | pi k b a t =>
      cases k with
      | many => rw [runPi] at p; obtain ⟨_,_,rfl,_,_⟩ := p.pi; rw [copies]
      | once => rw [copies] at h <;> first | contradiction | (intros; rename_i q; cases q)
    | lam k b a t =>
      rw [runLam] at p sn
      obtain ⟨_,_,rfl,_,q⟩ := starLam p
      rw [copies] at h ⊢
      simp only [settled,Bool.and_eq_true] at st sm
      simp only [Expr.lam.sizeOf_spec] at le
      exact ih t _ _ _ (by omega) st.2 h (w.up _) (sn.child .lamR) _ q sm.2
    | sigma b c a t =>
      rw [runSigma] at p sn
      obtain ⟨_,_,rfl,x,y⟩ := p.sigma
      rw [copies] at h ⊢
      simp only [settled,Bool.and_eq_true] at st sm
      simp only [Expr.sigma.sizeOf_spec] at le
      simp only [Bool.and_eq_true,Bool.or_eq_true] at h ⊢
      exact ⟨h.1.imp_right fun h => ih a _ _ _ (by omega) st.1 h w (sn.child .sigmaL) _ x sm.1,
        h.2.imp_right fun h => ih t _ _ _ (by omega) st.2 h (w.up _) (sn.child .sigmaR) _ y sm.2⟩
    | app f x =>
      rw [runApp] at p sn
      obtain ⟨_,sf,_⟩ := settledApp st
      rw [copies] at h
      simp only [Expr.app.sizeOf_spec] at le
      obtain ⟨pf,sF⟩ := M1.Total.reaches (sn.child .appL)
      obtain ⟨px,sX⟩ := M1.Total.reaches (sn.child .appR)
      have cf := ih f _ _ _ (by omega) sf h w (sn.child .appL) _ pf sF
      have rest := starTo (Compute.starApp pf px) p sm
      generalize M1.Total.nf (run s f) _ = F at *
      generalize M1.Total.nf (run s x) _ = X at *
      by_cases l : IsLam F
      · obtain ⟨k,b,a,T,rfl⟩ := l
        rw [copies] at cf
        simp only [settled,Bool.and_eq_true] at sF
        have go : Star (.app (.lam k b a T) X) (UK2.subst [X] T) := .cons (.beta (.same _) (.same _)) .refl
        have rest := starTo go rest sm
        rw [← runPlug] at rest
        refine copiesFixed (s := plug [X]) sF.2 cf (fun i g => ?_) rest sm
        cases i with
        | zero => cases g
        | succ i => exact ⟨i,by simp [plug],g⟩
      · rw [← Compute.starSettled rest (appSettled l sF sX),copies]; exact cf
    | fam k xs =>
      rw [runFam] at p sn
      obtain ⟨ys,rfl,meet⟩ := Param.starFam p
      simp only [settled] at st sm
      refine famCopies h meet (by simp) fun i l l' z => ?_
      obtain ⟨y,e,j⟩ := Param.meetAt meet (i := i) (x := run s xs[i]) (by simp [l])
      rw [List.getElem?_eq_getElem l'] at e; cases e
      have sy := listSettled sm _ (List.getElem_mem l')
      refine ih xs[i] _ _ _ ?_ (listSettled st _ (List.getElem_mem l)) z w (sn.child (.fam (List.mem_map_of_mem (List.getElem_mem l)))) _ (Param.starOf j sy) sy
      have := List.sizeOf_lt_of_mem (List.getElem_mem l)
      simp only [Expr.fam.sizeOf_spec] at le; omega
    | _ => rw [copies] at h <;> first | contradiction | (intros; contradiction)

theorem Copyable.sub {a} (h : Copyable d free a) (w : Images d s free free') (sn : SN (run s a)) : Copyable d free' (run s a) := by
  obtain ⟨n,p,st,c⟩ := h
  obtain ⟨q,sm⟩ := M1.Total.reaches sn
  exact ⟨_,q,sm,copiesRun st c w (sn.reds (p.map (run s) fun q => q.sub fun _ => .same _).reds) (starTo (p.map (run s) fun q => q.sub fun _ => .same _) q sm) sm⟩

theorem Copyable.step {a b} (h : Copyable d free a) (p : Star a b) : Copyable d free b := by
  obtain ⟨n,q,st,c⟩ := h
  exact ⟨n,starTo p q st,st,c⟩

theorem Copyable.join {a b} (h : Copyable d free a) (p : Join a b) : Copyable d free b := by
  obtain ⟨n,q,st,c⟩ := h
  exact ⟨n,Param.starOf (p.symm.trans q.join) st,st,c⟩
end
