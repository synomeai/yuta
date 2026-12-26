import Yuta.Kernel.UK3.SigAction
import Yuta.Kernel.UK3.Judgment

/-! Permission to copy. The checker asks every binder that may be used many
times for evidence that values of its type may be shared. `Judges` does not
record this. The evidence is kept by signature morphisms, by substitutions and
by steps, so it never has to be collected again. -/
namespace UK3
open UK2

variable {data : List String}

/-- The type of a binder that may be copied reaches one that may be shared. -/
def Share (data : List String) (b : Binder) : Prop :=
  (b.mode == .pass .reuse || b.mode == .pass .ghostReuse) = true →
    ∃ u, Star b.ty u ∧ shareShape data u = true

/-- Every binder inside a term has its evidence. -/
inductive Evident (data : List String) : Expr → Prop where
  | univ : Evident data (.univ l)
  | var : Evident data (.var i)
  | global : Evident data (.global k)
  | pi : Share data ⟨b,a⟩ → Evident data a → Evident data t → Evident data (.pi k b a t)
  | lam : Share data ⟨b,a⟩ → Evident data a → Evident data t → Evident data (.lam k b a t)
  | sigma : Share data ⟨b,a⟩ → Share data ⟨c,t⟩ → Evident data a → Evident data t →
      Evident data (.sigma b c a t)
  | app : Evident data f → Evident data x → Evident data (.app f x)
  | pack : Evident data s → Evident data x → Evident data y → Evident data (.pack s x y)
  | split : Evident data x → Evident data m → Evident data t → Evident data (.split x m t)
  | fam : (∀ x ∈ xs, Evident data x) → Evident data (.fam k xs)
  | intro : (∀ x ∈ xs, Evident data x) → Evident data (.intro k j xs)
  | elim : Evident data m → (∀ x ∈ bs, Evident data x) → Evident data x → Evident data (.elim k p m bs x)

theorem validated {b : Binder} (ok : b.validate data = .ok ()) : Share data b := by
  intro on
  unfold Binder.validate at ok
  simp only [on,ite_true,bindOK] at ok
  obtain ⟨u,run,ok⟩ := ok
  split at ok
  · exact ⟨u,Compute.star run,by assumption⟩
  · contradiction

/-! What the checker accepts is evident -/

theorem argumentsEvident {check : Bool → Expr → E Info} (ih : ∀ {live x p}, check live x = .ok p → Evident data x)
    {live seen bs xs u} (ok : checkArgsFrom check live seen bs xs = .ok u) : ∀ x ∈ xs, Evident data x := by
  induction bs generalizing seen xs u with
  | nil => cases xs with
    | nil => simp
    | cons => simp [checkArgsFrom,throw] at ok
  | cons b bs rec =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [checkArgsFrom,bindOK,pureOK] at ok
      obtain ⟨_,a,_,_,_,tail,_⟩ := ok
      exact List.forall_mem_cons.mpr ⟨ih a,rec tail⟩

theorem branchesEvident {d : Env} {n live g key m} {plans : List (List YutaUsage.Mode × Info)}
    (ih : ∀ {live g t p}, infer d n live g t = .ok p → Evident data t) {cs : Cases}
    (ok : (cs.mapM fun x => do
      let s ← branchScope key x.1.1 x.2.1 m
      let q ← infer d n live g x.2.2
      same q.ty (s.expected key x.1.2 x.1.1 m)
      pure (s.recursive,q)) = .ok plans) : ∀ x ∈ cs, Evident data x.2.2 := by
  induction cs generalizing plans with
  | nil => simp
  | cons x xs rec =>
    rw [List.mapM_cons] at ok
    simp only [bindOK,pureOK] at ok
    obtain ⟨_,⟨_,_,_,term,_⟩,_,tail,_⟩ := ok
    exact List.forall_mem_cons.mpr ⟨ih term,rec tail⟩

theorem inferEvident (d : Env) : ∀ n {live g t p}, infer d n live g t = .ok p → Evident d.data t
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

theorem shapeMoves {φ : String → String} {θ : SigMap} {d e : List String} (fam : θ.fam = φ)
    (keep : ∀ k, d.contains k = true → e.contains (φ k) = true) :
    ∀ {u}, shareShape d u = true → shareShape e (θ.act u) = true := by
  subst fam
  intro u
  induction u using shareShape.induct with
  | case1 | case2 => intro _; simp [SigMap.act,shareShape]
  | case3 => intro h; simpa [SigMap.act,shareShape] using keep _ (by simpa [shareShape] using h)
  | case4 b c a t ia it =>
    intro h
    simp only [shareShape,SigMap.act,Bool.and_eq_true,Bool.or_eq_true] at h ⊢
    exact ⟨h.1.imp_right ia,h.2.imp_right it⟩
  | case5 t => intro h; simp_all [shareShape]

variable {θ : SigMap} {d e : List String}

theorem Share.move (cl : θ.Closed) (keep : ∀ k, d.contains k = true → e.contains (θ.fam k) = true) {b : Binder}
    (h : Share d b) : Share e (θ.binder b) := by
  intro on
  obtain ⟨u,p,s⟩ := h on
  exact ⟨_,SigMap.star cl p,shapeMoves rfl keep s⟩

theorem Evident.move (cl : θ.Closed) (keep : ∀ k, d.contains k = true → e.contains (θ.fam k) = true)
    (glob : ∀ k, Evident e (θ.glob k)) {t} (h : Evident d t) : Evident e (θ.act t) := by
  induction h with
  | univ => rw [SigMap.act]; exact .univ
  | var => rw [SigMap.act]; exact .var
  | global => rw [SigMap.act]; exact glob _
  | pi s _ _ a t => rw [SigMap.act]; exact .pi (s.move cl keep) a t
  | lam s _ _ a t => rw [SigMap.act]; exact .lam (s.move cl keep) a t
  | sigma s r _ _ a t => rw [SigMap.act]; exact .sigma (s.move cl keep) (r.move cl keep) a t
  | app _ _ a b => rw [SigMap.act]; exact .app a b
  | pack _ _ _ a b c => rw [SigMap.act]; exact .pack a b c
  | split _ _ _ a b c => rw [SigMap.act]; exact .split a b c
  | fam _ ih => rw [SigMap.act]; exact .fam (by simpa using ih)
  | intro _ ih => rw [SigMap.act]; exact .intro (by simpa using ih)
  | elim _ _ _ m ih x => rw [SigMap.act]; exact .elim m (by simpa using ih) x

/-! Substitutions and steps carry evidence -/

variable {data : List String} {a r t : Expr}

theorem shapeRun {u : Expr} (s : Sub) (h : shareShape data u = true) : shareShape data (run s u) = true := by
  induction u using shareShape.induct generalizing s with
  | case1 => rw [runUniv]; exact h
  | case2 => rw [runPi]; simp [shareShape]
  | case3 => rw [runFam]; simpa [shareShape] using h
  | case4 b c a t ia it =>
    rw [runSigma]
    simp only [shareShape,Bool.and_eq_true,Bool.or_eq_true] at h ⊢
    exact ⟨h.1.imp_right (ia _),h.2.imp_right (it _)⟩
  | case5 t => simp_all [shareShape]

theorem shapeStep {u v : Expr} (p : Par u v) (h : shareShape data u = true) : shareShape data v = true := by
  induction u using shareShape.induct generalizing v with
  | case1 => cases p; exact h
  | case2 => cases p; simp [shareShape]
  | case3 => cases p; simpa [shareShape] using h
  | case4 b c a t ia it =>
    cases p with
    | sigma l m =>
      simp only [shareShape,Bool.and_eq_true,Bool.or_eq_true] at h ⊢
      exact ⟨h.1.imp_right (ia l),h.2.imp_right (it m)⟩
  | case5 t => simp_all [shareShape]

theorem shapeStar {u v : Expr} (p : Star u v) (h : shareShape data u = true) : shareShape data v = true := by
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

theorem Evident.run (P : Sub → Prop) (v : ∀ {s}, P s → ∀ i, Evident data (s i))
    (next : ∀ {s}, P s → P (up s)) (x : Evident data t) : ∀ {s}, P s → Evident data (run s t) := by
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

theorem Evident.sub {s : Sub} (x : Evident data t) (z : ∀ i, Evident data (s i)) :
    Evident data (UK3.run s t) := by
  have rename : ∀ {t} (f : Nat → Nat), Evident data t → Evident data (UK3.run (fun i => .var (f i)) t) := by
    intro t f x
    refine x.run (fun s => ∃ f : Nat → Nat, s = fun i => .var (f i))
      (by rintro _ ⟨f,rfl⟩ i; exact .var) ?_ ⟨f,rfl⟩
    rintro _ ⟨f,rfl⟩
    refine ⟨fun i => Nat.casesOn i 0 (fun k => f k + 1),?_⟩
    funext n; cases n <;> simp [up,lift,mapVars] <;> rfl
  refine x.run (fun s => ∀ i, Evident data (s i)) (fun p => p) ?_ z
  intro s p i
  cases i with
  | zero => exact .var
  | succ j => rw [up,← runShift]; exact rename _ (p j)

private theorem Evident.plugged {xs : List Expr} (x : Evident data t) (z : ∀ y ∈ xs, Evident data y) :
    Evident data (UK2.subst xs t) := by
  rw [← runPlug]
  apply x.sub
  intro i
  unfold plug
  cases h : xs[i]? with
  | none => exact .var
  | some => exact z _ (List.mem_of_getElem? h)

private theorem Evident.apps {xs : List Expr} (x : Evident data t) (z : ∀ y ∈ xs, Evident data y) :
    Evident data (UK2.apps t xs) := by
  induction xs generalizing t with
  | nil => exact x
  | cons y ys ih =>
    exact ih (.app x (z _ (List.mem_cons_self ..))) fun _ m => z _ (List.mem_cons_of_mem _ m)

theorem Evident.step (x : Evident data t) (p : Par t r) : Evident data r := by
  induction p using Par.rec
    (motive_2 := fun xs ys _ => (∀ x ∈ xs, Evident data x) → ∀ y ∈ ys, Evident data y) with
  | var => exact .var
  | global => exact .global
  | univ => exact .univ
  | app _ _ i j => cases x with | app f y => exact .app (i f) (j y)
  | lam l _ i j => cases x with | lam m a e => exact .lam (m.change l.join) (i a) (j e)
  | pi l _ i j => cases x with | pi m a e => exact .pi (m.change l.join) (i a) (j e)
  | sigma l k i j => cases x with
    | sigma m n a e => exact .sigma (m.change l.join) (n.change k.join) (i a) (j e)
  | pack _ _ _ i j k => cases x with | pack a b c => exact .pack (i a) (j b) (k c)
  | split _ _ _ i j k => cases x with | split a b c => exact .split (i a) (j b) (k c)
  | fam _ i => cases x with | fam a => exact .fam (i a)
  | intro _ i => cases x with | intro a => exact .intro (i a)
  | elim _ _ _ i j k => cases x with | elim a b c => exact .elim (i a) (j b) (k c)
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

theorem Evident.reduce (x : Evident data t) (p : Star t r) : Evident data r := by
  induction p with
  | refl => exact x
  | cons l _ i => exact i (x.step l)

end UK3
