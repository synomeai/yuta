import Yuta.Kernel.Validity
import Yuta.Kernel.Copies
import Yuta.Kernel.SigAction
import research.EnvironmentJudgment

/-! Permission to copy. The checker asks every binder that may be used many
times for evidence that values of its type may be shared. Typing alone does not
record this. The evidence is kept by signature morphisms, by substitutions and
by steps, so it never has to be collected again. -/
namespace Yuta.Metatheory
open Yuta.Term

variable {data : List String}

open Yuta.Decision.Total (SharingEvidence Shareable shareShape_iff stableOfSettled)

/-- The type of a binder that may be copied reaches one that may be shared. -/
def Share (data : List String) (b : Binder) : Prop :=
  b.mode.logical = .many →
    ∃ u, Star b.ty u ∧ Shareable data u

theorem validatedEvidence {b : Binder} {v} (ok : b.validate data = .ok v) :
    SharingEvidence (Shareable data) b := by
  intro mode
  simp only [Binder.validate,mode,BEq.rfl,ite_true,bindOK] at ok
  obtain ⟨u,run,ok⟩ := ok
  split at ok
  · obtain ⟨red,n⟩ := Compute.correct run
    exact ⟨u,red,stableOfSettled n,(shareShape_iff _ _).mp (by assumption)⟩
  · contradiction

theorem Share.ofEvidence {b : Binder} (h : SharingEvidence (Shareable data) b) : Share data b :=
  fun on => (h on).imp fun _ p => ⟨p.1,p.2.2⟩

theorem validated {b : Binder} (ok : b.validate data = .ok ()) : Share data b :=
  Share.ofEvidence (validatedEvidence ok)

/-! What the checker accepts is evident -/

theorem argumentsEvident {check : Bool → Expr → E Info} (ih : ∀ {live x p}, check live x = .ok p → Evident (Share data) x)
    {live seen bs xs u} (ok : checkArgsFrom check live seen bs xs = .ok u) : ∀ x ∈ xs, Evident (Share data) x :=
  checkArgsFrom_fold ok (fun _ _ xs _ => ∀ x ∈ xs, Evident (Share data) x)
    (by simp) (fun a _ tail => List.forall_mem_cons.mpr ⟨ih a,tail⟩)

theorem branchesEvident {d : Env} {n live g key m} {plans : List (List YutaUsage.Grant × Info)}
    (ih : ∀ {live g t p}, infer d n live g t = .ok p → Evident (Share data) t) {cs : Cases}
    (ok : (cs.mapM fun x => do
      let s ← branchScope key x.1.1 x.2.1 m
      let q ← infer d n live g x.2.2
      same q.ty (s.expected key x.1.2 x.1.1 m)
      pure (s.recursive,q)) = .ok plans) : ∀ x ∈ cs, Evident (Share data) x.2.2 := by
  refine mapM_fold ok (fun cs _ => ∀ x ∈ cs, Evident (Share data) x.2.2) (by simp) ?_
  intro x y xs ys one tail
  simp only [bindOK,pureOK] at one
  obtain ⟨_,_,_,term,_⟩ := one
  exact List.forall_mem_cons.mpr ⟨ih term,tail⟩

theorem inferEvident (d : Env) : ∀ n {live g t p}, infer d n live g t = .ok p → Evident (Share d.data) t
  | 0,_,_,_,_,h => by rw [infer] at h; contradiction
  | n+1,live,g,t,p,h => by
    have ih := @inferEvident d n
    cases t <;> simp only [infer,bindOK,pureOK,checkArgs,discardOK] at h
    case univ => exact .univ
    case var => exact .var
    case global => exact .global
    case pi =>
      obtain ⟨_,⟨_,a,_⟩,_,v,_,⟨_,b,_⟩,_⟩ := h
      exact .pi (validated v) (ih a) (ih b)
    case sigma =>
      obtain ⟨_,⟨_,a,_⟩,_,v,_,⟨_,b,_⟩,_,w,_⟩ := h
      exact .sigma (validated v) (validated w) (ih a) (ih b)
    case lam =>
      obtain ⟨_,⟨_,_,a,_⟩,_,v,_,b,_⟩ := h
      exact .lam (validated v) (ih a) (ih b)
    case app =>
      obtain ⟨_,a,_,_,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,_⟩ := h
        exact .app (ih a) (argumentsEvident ih u _ (by simp))
      · contradiction
    case pack =>
      obtain ⟨_,⟨_,_,a,_⟩,_,_,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,_⟩ := h
        have all := argumentsEvident ih u
        exact .pack (ih a) (all _ (by simp)) (all _ (by simp))
      · contradiction
    case split =>
      obtain ⟨_,x,_,_,h⟩ := h
      split at h
      · simp only [bindOK,pureOK,discardOK] at h
        obtain ⟨_,⟨_,_,m,_⟩,_,e,_⟩ := h
        exact .split (ih x) (ih m) (ih e)
      · contradiction
    case fam =>
      obtain ⟨_,_,_,⟨_,u⟩,_⟩ := h
      exact .fam (argumentsEvident ih u)
    case intro =>
      obtain ⟨_,_,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,_⟩ := h
        exact .intro (argumentsEvident ih u)
      · contradiction
    case elim k p m bs x =>
      obtain ⟨f,_,h⟩ := h
      split at h
      · rename_i coverage
        simp at coverage
        simp only [bindOK] at h
        obtain ⟨_,m,_,_,_,_,_,x,_,_,h⟩ := h
        split at h
        · split at h
          · rw [bindOK] at h
            obtain ⟨_,plans,_⟩ := h
            refine .elim (ih m) ?_ (ih x)
            have all := branchesEvident ih plans
            intro b mem
            obtain ⟨i,lt,eq⟩ := List.getElem_of_mem mem
            have lr : i < f.rows.length := coverage.2 ▸ lt
            have lp : i < p.length := coverage.1 ▸ lr
            have at_ : ((f.rows[i],i),p[i],b) ∈ f.rows.zipIdx.zip (p.zip bs) :=
              List.mem_iff_getElem?.mpr ⟨i,by simp [List.getElem?_zip_eq_some,lt,lr,lp,eq]⟩
            exact all _ at_
          · contradiction
        · contradiction
      · contradiction

/-! A morphism carries evidence -/

theorem shapeMoves {θ : SigMap} {d e : List String}
    (keep : ∀ k, d.contains k = true → e.contains (θ.fam k) = true) :
    ∀ {u}, Shareable d u → Shareable e (θ.act u) := by
  intro u
  induction u using Yuta.Decision.Total.Shareable.induct with
  | case1 | case2 => intro _; simp [SigMap.act,Shareable]
  | case3 => intro h; simpa [SigMap.act,Shareable] using keep _ (by simpa [Shareable] using h)
  | case4 b c a t ia it =>
    intro h
    simp only [Shareable,SigMap.act] at h ⊢
    exact ⟨h.1.imp_right ia,h.2.imp_right it⟩
  | case5 t => intro h; simp_all [Shareable]

variable {θ : SigMap} {d e : List String}

theorem Share.move (cl : θ.Closed) (keep : ∀ k, d.contains k = true → e.contains (θ.fam k) = true) {b : Binder}
    (h : Share d b) : Share e (θ.binder b) := by
  intro on
  obtain ⟨u,p,s⟩ := h on
  exact ⟨_,SigMap.star cl p,shapeMoves keep s⟩

theorem Evident.move (cl : θ.Closed) (keep : ∀ k, d.contains k = true → e.contains (θ.fam k) = true)
    (glob : ∀ k, Evident (Share e) (θ.glob k)) {t} (h : Evident (Share d) t) : Evident (Share e) (θ.act t) := by
  induction h <;> rw [SigMap.act]
  case global => exact glob _
  case pi s _ _ i j => exact .pi (s.move cl keep) i j
  case lam s _ _ i j => exact .lam (s.move cl keep) i j
  case sigma s r _ _ i j => exact .sigma (s.move cl keep) (r.move cl keep) i j
  all_goals
    constructor <;> first | assumption | simpa

/-! Substitutions and steps carry evidence -/

variable {data : List String} {a r t : Expr}

theorem shapeRun {u : Expr} (s : Sub) (h : Shareable data u) : Shareable data (run s u) := by
  induction u using Yuta.Decision.Total.Shareable.induct generalizing s with
  | case1 => rw [runUniv]; exact h
  | case2 => rw [runPi]; simp [Shareable]
  | case3 => rw [runFam]; simpa [Shareable] using h
  | case4 b c a t ia it =>
    rw [runSigma]
    simp only [Shareable] at h ⊢
    exact ⟨h.1.imp_right (ia _),h.2.imp_right (it _)⟩
  | case5 t => simp_all [Shareable]

theorem shapeStep {u v : Expr} (p : Par u v) (h : Shareable data u) : Shareable data v := by
  induction u using Yuta.Decision.Total.Shareable.induct generalizing v with
  | case1 => cases p; exact h
  | case2 => cases p; simp [Shareable]
  | case3 => cases p; simpa [Shareable] using h
  | case4 b c a t ia it =>
    cases p with
    | sigma l m =>
      simp only [Shareable] at h ⊢
      exact ⟨h.1.imp_right (ia l),h.2.imp_right (it m)⟩
  | case5 t => simp_all [Shareable]

theorem shapeStar {u v : Expr} (p : Star u v) (h : Shareable data u) : Shareable data v := by
  induction p with
  | refl => exact h
  | cons l _ ih => exact ih (shapeStep l h)

theorem Share.sub {b} (h : Share data ⟨b,a⟩) (s : Sub) : Share data ⟨b,run s a⟩ := by
  intro on
  obtain ⟨u,p,x⟩ := h on
  exact ⟨_,p.map _ fun q => q.sub fun _ => .same _,shapeRun s x⟩

theorem Share.change {b} (h : Share data ⟨b,a⟩) (j : Join a r) : Share data ⟨b,r⟩ := by
  intro on
  obtain ⟨u,p,x⟩ := h on
  obtain ⟨z,l,m⟩ := p.join.symm.trans j
  exact ⟨z,m,shapeStar l x⟩

/-- Transport only needs a stable reduct, regardless of how it was obtained. -/
theorem Share.atStable {b : Binder} {n} (h : Share data b) (on : b.mode.logical = .many)
    (p : Star b.ty n) (z : Yuta.Decision.Total.StableForm n) : Shareable data n := by
  obtain ⟨_,r,s⟩ := (Share.change (a := b.ty) (b := b.mode) h p.join) on
  rw [z r]; exact s

/-- Only a repeated binder needs a stable reduct to upgrade reachable evidence. -/
theorem sharingEvidence_iff {b : Binder} :
    SharingEvidence (Shareable data) b ↔ Share data b ∧
      (b.mode.logical = .many → ∃ n, Star b.ty n ∧ Yuta.Decision.Total.StableForm n) := by
  constructor
  · exact fun h => ⟨Share.ofEvidence h,fun on => (h on).imp fun _ p => ⟨p.1,p.2.1⟩⟩
  · rintro ⟨h,normal⟩ on
    obtain ⟨n,p,z⟩ := normal on
    exact ⟨n,p,z,h.atStable on p z⟩

theorem Evident.run (P : Sub → Prop) (v : ∀ {s}, P s → ∀ i, Evident (Share data) (s i))
    (next : ∀ {s}, P s → P (up s)) (x : Evident (Share data) t) : ∀ {s}, P s → Evident (Share data) (run s t) := by
  induction x with
  | var => intro s p; rw [runVar]; exact v p _
  | global => intro s p; rw [runGlobal]; exact .global
  | univ => intro s p; rw [runUniv]; exact .univ
  | app _ _ i j => intro s p; rw [runApp]; exact .app (i p) (j p)
  | pi m _ _ i j => intro s p; rw [runPi]; exact .pi (m.sub _) (i p) (j (next p))
  | lam m _ _ i j => intro s p; rw [runLam]; exact .lam (m.sub _) (i p) (j (next p))
  | sigma m n _ _ i j => intro s p; rw [runSigma]; exact .sigma (m.sub _) (n.sub _) (i p) (j (next p))
  | pack _ _ _ i j k => intro s p; rw [runPack]; exact .pack (i p) (j p) (k p)
  | split _ _ _ i j k => intro s p; rw [runSplit]; exact .split (i p) (j (next p)) (k (next (next p)))
  | fam _ i => intro s p; rw [runFam]; exact .fam (by simpa using fun x mem => i x mem p)
  | intro _ i => intro s p; rw [runIntro]; exact .intro (by simpa using fun x mem => i x mem p)
  | elim _ _ _ i j k =>
    intro s p; rw [runElim]
    exact .elim (i p) (by simpa using fun x mem => j x mem p) (k p)

theorem Evident.sub {s : Sub} (x : Evident (Share data) t) (z : ∀ i, Evident (Share data) (s i)) :
    Evident (Share data) (Yuta.Metatheory.run s t) := by
  refine x.run (fun s => ∀ i, Evident (Share data) (s i)) (fun p => p) ?_ z
  rintro s p (_|j)
  · exact .var
  · rw [up,← runShift]
    exact (p j).run Yuta.Admission.Renaming
      (fun r i => by obtain ⟨_,e⟩ := r i; rw [e]; exact .var)
      Yuta.Admission.Renaming.up (Yuta.Admission.shiftRenaming 1)

private theorem Evident.plugged {xs : List Expr} (x : Evident (Share data) t) (z : ∀ y ∈ xs, Evident (Share data) y) :
    Evident (Share data) (Yuta.Term.subst xs t) := by
  rw [← runPlug]
  apply x.sub
  intro i
  unfold plug
  cases h : xs[i]? with
  | none => exact .var
  | some => exact z _ (List.mem_of_getElem? h)

private theorem Evident.apps {xs : List Expr} (x : Evident (Share data) t) (z : ∀ y ∈ xs, Evident (Share data) y) :
    Evident (Share data) (Yuta.Term.apps t xs) := by
  induction xs generalizing t with
  | nil => exact x
  | cons y ys ih =>
    exact ih (.app x (z _ (List.mem_cons_self ..))) fun _ m => z _ (List.mem_cons_of_mem _ m)

theorem Evident.step (x : Evident (Share data) t) (p : Par t r) : Evident (Share data) r := by
  induction p using Par.rec
    (motive_2 := fun xs ys _ => (∀ x ∈ xs, Evident (Share data) x) → ∀ y ∈ ys, Evident (Share data) y) with
  | var | global | univ => constructor
  | app | lam | pi | sigma | pack | split | fam | intro | elim =>
    cases x
    constructor <;> solve_by_elim only [Share.change, Par.join, *]
  | beta _ _ i j =>
    cases x with
    | app f y => cases f with | lam _ _ b => exact (i b).plugged (by simpa using j y)
  | pair _ _ _ i j k =>
    cases x with
    | split a _ c => cases a with | pack _ a b => exact (i c).plugged (by simpa using ⟨k b,j a⟩)
  | iota _ _ _ arm _ _ i j k =>
    cases x with
    | elim m bs x =>
      cases x with
      | intro xs =>
        refine (j bs _ (List.mem_of_getElem? arm)).apps ?_
        intro y mem
        obtain ⟨⟨z,r⟩,at_,mem⟩ := List.mem_flatMap.mp mem
        have z := k xs z (List.of_mem_zip at_).1
        simp only at mem
        split at mem <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        · rcases mem with rfl|rfl
          · exact z
          · exact .elim (i m) (j bs) z
        · subst mem; exact z
  | nil => rename_i mem; contradiction
  | cons _ _ i j =>
    rename_i h y mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact i (h _ (List.mem_cons_self ..))
    · exact j (fun _ m => h _ (List.mem_cons_of_mem _ m)) y mem

theorem Evident.reduce (x : Evident (Share data) t) (p : Star t r) : Evident (Share data) r := by
  induction p with
  | refl => exact x
  | cons l _ i => exact i (x.step l)

end Yuta.Metatheory
