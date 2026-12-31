import Yuta.Surface.Reader
import Yuta.Surface.Image

/-! What a yes of the second reading says. A case of `Reread` has unknown
constants and equations about them. Give every constant a closed term, `θ`, so
that the equations hold. Then what the reading computes and replaces does not
change a term (`settleSame`), and two terms that it calls equal are equal
(`equalSame`).

Equal means here: equal by computation and by the rule that a move along an
equation is its body (`Agree`). Closed terms of data that are equal in this way
show one value (`Agree.value`), and so does every closed program of data around
them, whether the terms are functions or not (`Agree.inside`). -/
namespace Surface.Reread
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory
open Yuta.Admission.Many (erase eraseJoin eraseRun eraseLift Under)
open Yuta.Admission.Moves (Even Drop Drops)

variable {θ : SigMap}

/-- Equal by computation and the rule for moves, when `θ` gives the constants
their values. The types written in the terms may differ. -/
def Agree (θ : SigMap) (a b : Expr) : Prop := Even (erase (θ.act a)) (erase (θ.act b))
theorem Agree.refl (a) : Agree θ a a := Even.refl _
theorem Agree.symm {a b} (h : Agree θ a b) : Agree θ b a := Even.symm h
theorem Agree.trans {a b c} (h : Agree θ a b) (k : Agree θ b c) : Agree θ a c := Even.trans h k
theorem Agree.of {a b} (h : Join (θ.act a) (θ.act b)) : Agree θ a b := Even.of (eraseJoin h)

theorem Agree.two {a a' b b'} (f : Expr → Expr → Expr) (h : Agree θ a a') (k : Agree θ b b')
    (e : ∀ x y, erase (θ.act (f x y)) = f (erase (θ.act x)) (erase (θ.act y)))
    (l : ∀ {u v x y}, Par u v → Par x y → Par (f u x) (f v y)) (r : ∀ {u v x y}, Drop u v → Drop x y → Drop (f u x) (f v y)) :
    Agree θ (f a b) (f a' b') := by
  unfold Agree at *
  rw [e,e]
  exact (h.map (f · _) (l · (.same _)) (r · (.same _))).trans (k.map (f _ ·) (l (.same _) ·) (r (.same _) ·))

/-! A motive and the branches skip the first arguments. -/

/-- `n` binders that `t` does not use. -/
def skip (c : YutaUsage.Calls) : Nat → Expr → Expr
  | 0,t => t
  | n+1,t => .lam c .index (.univ 0) (Yuta.Term.lift 1 (skip c n t))
theorem eraseIdle (f : Needs) (c t) : erase (f.idle c t) = skip c f.types.length (erase t) := by
  unfold Needs.idle
  have : ∀ qs : List (Expr × Nat), erase (qs.foldr (fun (a,i) t => .lam c .index (Yuta.Term.subst (f.args.take i).reverse a) (Yuta.Term.lift 1 t)) t) = skip c qs.length (erase t) := by
    intro qs
    induction qs with
    | nil => rfl
    | cons q qs ih => simp only [List.foldr_cons,erase,eraseLift,ih]; rfl
  simpa using this f.types.zipIdx
theorem erasesIdle (f : Needs) (c) (g : Expr → Expr) (ts : List Expr) :
    ((ts.map g).map (f.idle c)).map erase = (ts.map fun t => erase (g t)).map (skip c f.types.length) := by
  simp only [List.map_map]; exact List.map_congr_left fun t _ => eraseIdle ..
theorem parSkip {c n t u} (h : Par t u) : Par (skip c n t) (skip c n u) := by
  induction n with | zero => exact h | succ n ih => exact .lam (.same _) (ih.shifted 1)
theorem dropSkip {c n t u} (h : Drop t u) : Drop (skip c n t) (skip c n u) := by
  induction n with | zero => exact h | succ n ih => exact .lam (.same _) (ih.shifted 1)
theorem parsSkip {c n} : ∀ {xs ys}, Pars xs ys → Pars (xs.map (skip c n)) (ys.map (skip c n))
  | [],_,.nil => .nil
  | _::_,_,.cons a b => .cons (parSkip a) (parsSkip b)
theorem dropsSkip {c n} : ∀ {xs ys}, Drops xs ys → Drops (xs.map (skip c n)) (ys.map (skip c n))
  | [],_,.nil => .nil
  | _::_,_,.cons a b => .cons (dropSkip a) (dropsSkip b)
theorem parsFront (as : List Expr) {xs ys} (h : Pars xs ys) : Pars (as ++ xs) (as ++ ys) := by
  induction as with | nil => exact h | cons a _ ih => exact .cons (.same a) ih
theorem dropsFront (as : List Expr) {xs ys} (h : Drops xs ys) : Drops (as ++ xs) (as ++ ys) := by
  induction as with | nil => exact h | cons a _ ih => exact .cons (.same a) ih
theorem underSkip {c m b t} (h : Under m b t) : ∀ n, Under (n+m) (skip c n b) t
  | 0 => by rw [Nat.zero_add]; exact h
  | n+1 => by rw [Nat.add_right_comm]; exact .under (underSkip h n)

inductive Alike (θ : SigMap) : List Expr → List Expr → Prop where
  | nil : Alike θ [] []
  | cons : Agree θ x y → Alike θ xs ys → Alike θ (x::xs) (y::ys)
theorem Alike.all : ∀ xs, Alike θ xs xs
  | [] => .nil
  | _::xs => .cons (.refl _) (.all xs)
theorem Alike.join {xs ys} (h : Alike θ xs ys) (f : List Expr → Expr) (k : ∀ {us vs}, Pars us vs → Par (f us) (f vs))
    (r : ∀ {us vs}, Drops us vs → Drop (f us) (f vs)) : Even (f (xs.map fun t => erase (θ.act t))) (f (ys.map fun t => erase (θ.act t))) := by
  induction h generalizing f with
  | nil => exact .refl _
  | @cons x y xs ys a _ ih =>
    exact (Even.map a (fun w => f (w::xs.map fun t => erase (θ.act t))) (fun p => k (.cons p (.same _))) (fun p => r (.cons p (.same _)))).trans
      (ih (fun ws => f (erase (θ.act y)::ws)) (fun p => k (.cons (.same _) p)) (fun p => r (.cons (.same _) p)))

theorem Agree.pi {k b a a' t t'} (h : Agree θ a a') (w : Agree θ t t') : Agree θ (.pi k b a t) (.pi k b a' t') :=
  .two (.pi k b) h w (fun _ _ => by simp [SigMap.act,erase]) .pi .pi
theorem Agree.lam {k b a a' t t'} (w : Agree θ t t') : Agree θ (.lam k b a t) (.lam k b a' t') := by
  unfold Agree at *; simp only [SigMap.act,erase]
  exact w.map (.lam k b _) (.lam (.same _) ·) (.lam (.same _) ·)
theorem Agree.sigma {k b a a' t t'} (h : Agree θ a a') (w : Agree θ t t') : Agree θ (.sigma k b a t) (.sigma k b a' t') :=
  .two (.sigma k b) h w (fun _ _ => by simp [SigMap.act,erase]) .sigma .sigma
theorem Agree.app {a a' t t'} (h : Agree θ a a') (w : Agree θ t t') : Agree θ (.app a t) (.app a' t') :=
  .two .app h w (fun _ _ => by simp [SigMap.act,erase]) .app .app
theorem Agree.pack {a a' b b' c c'} (w : Agree θ b b') (z : Agree θ c c') : Agree θ (.pack a b c) (.pack a' b' c') := by
  unfold Agree at *; simp only [SigMap.act,erase]
  exact (w.map (.pack _ · _) (.pack (.same _) · (.same _)) (.pack (.same _) · (.same _))).trans
    (z.map (.pack _ _ ·) (.pack (.same _) (.same _) ·) (.pack (.same _) (.same _) ·))
theorem Agree.split {a a' b b' c c'} (w : Agree θ a a') (z : Agree θ c c') : Agree θ (.split a b c) (.split a' b' c') := by
  unfold Agree at *; simp only [SigMap.act,erase]
  exact (w.map (.split · _ _) (.split · (.same _) (.same _)) (.split · (.same _) (.same _))).trans
    (z.map (.split _ _ ·) (.split (.same _) (.same _) ·) (.split (.same _) (.same _) ·))
theorem Agree.fam {k xs ys} (h : Alike θ xs ys) : Agree θ (.fam k xs) (.fam k ys) := by
  unfold Agree; simp only [SigMap.act,erase,List.map_append,List.map_map]
  exact h.join (fun ws => .fam _ (_ ++ ws)) (fun p => .fam (parsFront _ p)) fun p => .fam (dropsFront _ p)
theorem Agree.intro {k j xs ys} (h : Alike θ xs ys) : Agree θ (.intro k j xs) (.intro k j ys) := by
  unfold Agree; simp only [SigMap.act,erase,List.map_append,List.map_map]
  exact h.join (fun ws => .intro _ _ (_ ++ ws)) (fun p => .intro (parsFront _ p)) fun p => .intro (dropsFront _ p)
theorem Agree.elim {k p m m' bs bs' x x'} (w : Alike θ bs bs') (z : Agree θ x x') :
    Agree θ (.elim k p m bs x) (.elim k p m' bs' x') := by
  unfold Agree at *; simp only [SigMap.act,erase,erasesIdle]
  exact (w.join (fun ws => .elim _ _ _ (ws.map (skip .once (θ.fam k).types.length)) _) (fun p => .elim (.same _) (parsSkip p) (.same _)) (fun p => .elim (.same _) (dropsSkip p) (.same _))).trans
    (z.map (.elim _ _ _ _ ·) (.elim (.same _) (.same _) ·) (.elim (.same _) (.same _) ·))

theorem actErase (t : Expr) : ∀ {u}, erase t = erase u → erase (θ.act t) = erase (θ.act u) := by
  have e : ∀ t, erase (θ.act (erase t)) = erase (θ.act t) := by
    intro t
    induction t using Expr.rec (motive_2 := fun xs => (xs.map erase).map (erase ∘ θ.act) = xs.map (erase ∘ θ.act)) with
    | fam _ _ a | intro _ _ _ a => simp only [erase,SigMap.act,List.map_append]; rw [List.map_map,a,List.map_map]
    | elim _ _ _ _ _ _ b c => simp only [erase,SigMap.act,erasesIdle,c]; rw [show (fun t => erase (θ.act t)) = erase ∘ θ.act from rfl,b]
    | _ => simp_all [erase,SigMap.act]
  intro u h; rw [← e t,h,e]

/-- A branch that ignores its fields does so for every value of the constants. -/
theorem ignoresUnder (cl : θ.Closed) : ∀ {n b t}, ignores n b = some t → Under n (erase (θ.act b)) (erase (θ.act t))
  | 0,_,_,h => by cases h; exact .bare
  | n+1,b,t,h => by
    cases b <;> simp only [ignores,reduceCtorEq] at h
    rename_i k c a e
    split at h
    · rename_i q
      have q := actErase (θ := θ) _ ((eq_of_beq q).trans (eraseLift 1 _).symm)
      rw [SigMap.actLift cl,eraseLift] at q
      simp only [SigMap.act,erase,q]
      exact .under (ignoresUnder cl h)
    · cases h

/-- **A move along an equation may be dropped**, also under a binder. -/
theorem unmovedAgree (cl : θ.Closed) (t : Expr) : Agree θ t (unmoved t) := by
  induction t using Expr.rec (motive_2 := fun xs => Alike θ xs (xs.map unmoved)) with
  | nil => exact .nil
  | cons _ _ a b => exact .cons a b
  | var | univ | global => unfold unmoved; exact .refl _
  | pi _ _ _ _ a b => unfold unmoved; exact .pi a b
  | lam _ _ _ _ _ b => unfold unmoved; exact .lam b
  | sigma _ _ _ _ a b => unfold unmoved; exact .sigma a b
  | app _ _ a b => unfold unmoved; exact .app a b
  | pack _ _ _ _ b c => unfold unmoved; exact .pack b c
  | split _ _ _ a _ c => unfold unmoved; exact .split a c
  | fam _ _ a => unfold unmoved; exact .fam a
  | intro _ _ _ a => unfold unmoved; exact .intro a
  | elim k p m bs x _ b c =>
    unfold unmoved
    split <;> try contradiction
    · rename_i e
      cases e
      split
      · rename_i t h
        split at h
        · rename_i f
          simp only [Bool.and_eq_true] at f
          refine (Agree.elim (m' := m) b (.refl x)).trans ?_
          unfold Agree
          simp only [SigMap.act,erase,List.map_cons,List.map_nil,eraseIdle]
          refine ⟨_,.drop (.drop (by simpa using f.2) ?_ (.same _)) .refl,.refl⟩
          rw [List.length_append,List.length_replicate,← cl.even]
          exact underSkip (ignoresUnder cl h) _
        · cases h
      · exact .elim b c
    · rename_i e; cases e; exact .elim b c
    · exact .refl _

/-- Equal terms may take each other's place, also under binders. -/
theorem replaceSame (cl : θ.Closed) {x y} (h : Agree θ x y) (e : Expr) : ∀ d, Agree θ e (replace x y d e) := by
  have here : ∀ {d e v}, Agree θ e v → Agree θ e (if sameHead e x && e == lift d x then lift d y else v) := by
    intro d e v k
    split
    · rename_i q
      rw [eq_of_beq (Bool.and_eq_true_iff.mp q).2]
      unfold Agree
      rw [SigMap.actLift cl,SigMap.actLift cl,eraseLift,eraseLift]
      exact Even.map h _ (·.shifted _) (·.shifted _)
    · exact k
  induction e using Expr.rec (motive_2 := fun es => ∀ d, Alike θ es (replaceAll x y d es)) with
  | nil => exact .nil
  | cons _ _ a b => rename_i d; rw [replaceAll]; exact .cons (a d) (b d)
  | var | univ | global => intro d; rw [replace.eq_def]; exact here (.refl _)
  | pi _ _ _ _ a b => intro d; rw [replace.eq_def]; exact here (.pi (a d) (b (d+1)))
  | lam _ _ _ _ a b => intro d; rw [replace.eq_def]; exact here (.lam (b (d+1)))
  | sigma _ _ _ _ a b => intro d; rw [replace.eq_def]; exact here (.sigma (a d) (b (d+1)))
  | app _ _ a b => intro d; rw [replace.eq_def]; exact here (.app (a d) (b d))
  | pack _ _ _ a b c => intro d; rw [replace.eq_def]; exact here (.pack (b d) (c d))
  | split _ _ _ a b c => intro d; rw [replace.eq_def]; exact here (.split (a d) (c (d+2)))
  | fam _ _ a => intro d; rw [replace.eq_def]; exact here (.fam (a d))
  | intro _ _ _ a => intro d; rw [replace.eq_def]; exact here (.intro (a d))
  | elim _ _ _ _ _ a b c => intro d; rw [replace.eq_def]; exact here (Agree.elim (b d) (c d))

/-- The equations hold for these terms. -/
def Holds (θ : SigMap) (facts : List (Expr × Expr)) : Prop := ∀ f ∈ facts, Agree θ f.1 f.2
/-- The names with a body stand for it. -/
def Defines (θ : SigMap) (defs : List (String × Expr)) : Prop := ∀ k t, defs.lookup k = some t → Agree θ (.global k) t

theorem expandSame {defs} (h : Defines θ defs) (e : Expr) : Agree θ e (expand defs e) := by
  induction e using Expr.rec (motive_2 := fun es => Alike θ es (es.map (expand defs))) with
  | nil => exact .nil
  | cons _ _ a b => exact .cons a b
  | global k =>
    rw [expand]
    cases q : defs.lookup k with
    | none => exact .refl _
    | some t => exact h k t q
  | var | univ => rw [expand] <;> first | exact .refl _ | simp
  | pi _ _ _ _ a b => rw [expand]; exact .pi a b
  | lam _ _ _ _ a b => rw [expand]; exact .lam b
  | sigma _ _ _ _ a b => rw [expand]; exact .sigma a b
  | app _ _ a b => rw [expand]; exact .app a b
  | pack _ _ _ a b c => rw [expand]; exact .pack b c
  | split _ _ _ a b c => rw [expand]; exact .split a c
  | fam _ _ a => rw [expand]; exact .fam a
  | intro _ _ _ a => rw [expand]; exact .intro a
  | elim _ _ _ _ _ a b c => rw [expand]; exact Agree.elim b c

theorem computeSame (cl : θ.Closed) {t u} (h : compute t = .ok u) : Agree θ t u := .of (SigMap.join cl (Compute.star h))

theorem lookupEdge {x y : Expr} {fs : Equations} (h : fs.lookup x = some y) : (x,y) ∈ fs := by
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

/-- Selecting an equation only needs reflexivity for missing keys. -/
theorem targetRel {rel : Expr → Expr → Prop} (refl : ∀ t, rel t t)
    {fs : Equations} (h : ∀ p ∈ fs, rel p.1 p.2) (t) : rel t (target fs t) := by
  unfold target
  cases p : fs.lookup t with
  | none => exact refl _
  | some u => exact h _ (lookupEdge p)

theorem layerSame {f : Expr → Expr} (h : ∀ t, Agree θ t (f t)) (t) : Agree θ t (layer f t) := by
  have many : ∀ ts, Alike θ ts (ts.map f) := by
    intro ts
    induction ts with
    | nil => exact .nil
    | cons x xs ih => exact .cons (h x) ih
  cases t <;> simp only [layer]
  · exact .refl _
  · exact .refl _
  · exact .pi (h _) (h _)
  · exact .lam (h _)
  · exact .app (h _) (h _)
  · exact .sigma (h _) (h _)
  · exact .pack (h _) (h _)
  · exact .split (h _) (h _)
  · exact .refl _
  · exact .fam (many _)
  · exact .intro (many _)
  · exact .elim (many _) (h _)

theorem canonSame {fs} (h : Holds θ fs) (t) : Agree θ t (canon fs t) := by
  induction t using Expr.rec (motive_2 := fun ts => Alike θ ts (ts.map (canon fs))) with
  | nil => exact .nil
  | cons _ _ a b => exact .cons a b
  | _ =>
    rw [canon_layer]; simp only [layer]
    refine Agree.trans ?_ (targetRel Agree.refl h _)
    first
    | exact .refl _
    | exact .pi (by assumption) (by assumption)
    | exact .lam (by assumption)
    | exact .sigma (by assumption) (by assumption)
    | exact .app (by assumption) (by assumption)
    | exact .pack (by assumption) (by assumption)
    | exact .split (by assumption) (by assumption)
    | exact .fam (by assumption)
    | exact .intro (by assumption)
    | exact .elim (by assumption) (by assumption)

theorem reduceWithSame (cl : θ.Closed) {facts} (h : Holds θ facts) {seen t u}
    (q : reduceWith facts seen t = .ok u) : Agree θ t u := by
  rw [reduceWith] at q
  dsimp only at q
  split at q
  · cases q; exact .refl _
  · rw [bindOK] at q
    obtain ⟨v,p,q⟩ := q
    have k := (canonSame h t).trans (computeSame cl p)
    split at q
    · cases q; exact canonSame h _
    · split at q
      · exact k.trans (reduceWithSame cl h q)
      · split at q
        · exact k.trans (reduceWithSame cl h q)
        · cases q; exact k.trans (canonSame h _)
termination_by ((remaining facts seen).length, nodes t)
decreasing_by
  · exact Prod.Lex.right _ (by assumption)
  · exact Prod.Lex.left _ _ (freshMask (by assumption))

theorem settleAtSame (cl : θ.Closed) {facts} (h : Holds θ facts) {t u}
    (q : settleAt facts t = .ok u) : Agree θ t u := by
  unfold settleAt at q
  split at q
  · cases q; exact .refl _
  · exact reduceWithSame cl h q

/-- **Settling a term keeps what it says**, whatever the unknown constants are. -/
theorem settleSame (cl : θ.Closed) {defs facts t u} (d : Defines θ defs) (h : Holds θ facts)
    (q : settleIn defs facts t = .ok u) : Agree θ t u := by
  rw [settleIn,bindOK] at q
  obtain ⟨a,p,q⟩ := q
  rw [bindOK] at q
  obtain ⟨b,r,q⟩ := q
  exact ((((expandSame d t).trans (computeSame cl p)).trans (unmovedAgree cl a)).trans (computeSame cl r)).trans (settleAtSame cl h q)

theorem openedSame {facts} (h : Holds θ facts) (t) :
    Agree θ t (openedAt facts t) := by
  unfold openedAt
  split
  · exact .refl _
  · exact canonSame h t

/-! ### Comparing by names -/

/-- What the bodies and a view have in common. -/
structure Bodies (θ : SigMap) (δ : Names.Bodies) : Prop where
  closed : θ.Closed
  body : ∀ k i t, δ k = some (i,t) → θ.glob k = θ.act t

/-- For computation it suffices that each checked body represents
its global. Placement may already have reduced the body. -/
structure BodyAgreement (θ : SigMap) (δ : Names.Bodies) : Prop where
  closed : θ.Closed
  body : ∀ k i t, δ k = some (i,t) → Agree θ (.global k) t

theorem Bodies.agrees {δ} (w : Bodies θ δ) : BodyAgreement θ δ := by
  refine ⟨w.closed,fun k i t h => ?_⟩
  unfold Agree
  rw [SigMap.act,w.body _ _ _ h]
  exact .refl _

section
open Names (weak reveal none_ parts pairwise similarBy similar Tells)
variable {δ : Names.Bodies}
theorem Agree.reduce (cl : θ.Closed) {t u} (h : Star t u) : Agree θ t u := .of (SigMap.join cl h)

theorem weakAgrees (w : BodyAgreement θ δ) : ∀ n t, Agree θ t (weak δ n t)
  | 0,t => by rw [weak]; exact .refl _
  | n+1,t => by
    have ih := weakAgrees w n
    cases t with
    | app f x =>
      have h := Agree.app (ih f) (.refl x)
      rw [weak]
      split
      · rename_i e; rw [e] at h
        exact (h.trans (.reduce w.closed (.cons (.beta (.same _) (.same _)) .refl))).trans (ih _)
      · exact h
    | split x m b =>
      have h := Agree.split (b := m) (b' := m) (ih x) (.refl b)
      rw [weak]
      split
      · rename_i e; rw [e] at h
        exact (h.trans (.reduce w.closed (.cons (.pair (.same _) (.same _) (.same _)) .refl))).trans (ih _)
      · exact h
    | elim k p m bs x =>
      have h : Agree θ (.elim k p m bs x) (.elim k p m bs (weak δ n x)) := Agree.elim (.all bs) (ih x)
      rw [weak]
      simp only
      split
      · rename_i e; exact (h.trans (.reduce w.closed (Names.stepStar e))).trans (ih _)
      · exact h
    | global k =>
      rw [weak]
      split
      · rename_i i t e
        exact (w.body _ _ _ e).trans (ih t)
      · exact .refl _
    | _ => rw [weak] <;> first | exact .refl _ | simp

theorem weakSame (w : Bodies θ δ) : ∀ n t, Agree θ t (weak δ n t) := weakAgrees w.agrees

theorem revealAgrees (w : BodyAgreement θ δ) (t) : Agree θ (reveal δ t) t := by
  induction t using reveal.induct with
  | case1 k =>
    rw [reveal]
    cases h : δ k with
    | none => exact .refl _
    | some z => exact (w.body k z.1 z.2 h).symm
  | case2 f x ih => rw [reveal]; exact .app ih (.refl _)
  | case3 x m b ih => rw [reveal]; exact .split ih (.refl _)
  | case4 k p m bs x ih => rw [reveal]; exact .elim (.all _) ih
  | case5 t => simp only [reveal]; exact .refl _

theorem revealSame (w : Bodies θ δ) (t) : θ.act (reveal δ t) = θ.act t := by
  induction t using reveal.induct with
  | case1 k =>
    rw [reveal]
    cases h : δ k with
    | none => rfl
    | some z => simp only [Option.elim,SigMap.act]; exact (w.body k z.1 z.2 h).symm
  | case2 _ _ ih | case3 _ _ _ ih | case4 _ _ _ _ _ ih => simp only [reveal,SigMap.act,ih]
  | case5 t => simp only [reveal]

theorem pairwiseTells {go} (h : ∀ a b, Tells (go a b) (Agree θ a b)) : ∀ xs ys, Tells (pairwise go xs ys) (Alike θ xs ys)
  | [],[] => .pureTrue .nil
  | x::xs,y::ys => fun n r => by
    obtain ⟨a,b⟩ := Tells.both (h x y) (pairwiseTells h xs ys) n r
    exact .cons a b
  | [],_::_ | _::_,[] => .pureFalse

theorem partsTells {go} (h : ∀ a b, Tells (go a b) (Agree θ a b)) (a b) : Tells (parts go a b) (Agree θ a b) := by
  unfold parts
  split
  · refine .ite (fun ⟨p,q⟩ => ?_) fun _ => .pureFalse
    subst p; subst q; exact (Tells.both (h _ _) (h _ _)).imp fun ⟨x,y⟩ => .pi x y
  · refine .ite (fun ⟨p,q⟩ => ?_) fun _ => .pureFalse
    subst p; subst q; exact (Tells.both (h _ _) (h _ _)).imp fun ⟨_,y⟩ => .lam y
  · refine .ite (fun ⟨p,q⟩ => ?_) fun _ => .pureFalse
    subst p; subst q; exact (Tells.both (h _ _) (h _ _)).imp fun ⟨x,y⟩ => .sigma x y
  · exact (Tells.both (h _ _) (h _ _)).imp fun ⟨x,y⟩ => .app x y
  · exact (Tells.both (h _ _) (Tells.both (h _ _) (h _ _))).imp fun ⟨_,y,z⟩ => .pack y z
  · exact (Tells.both (h _ _) (Tells.both (h _ _) (h _ _))).imp fun ⟨x,_,z⟩ => .split x z
  · refine .ite (fun p => ?_) fun _ => .pureFalse
    subst p; exact (pairwiseTells h _ _).imp .fam
  · refine .ite (fun ⟨p,q⟩ => ?_) fun _ => .pureFalse
    subst p; subst q; exact (pairwiseTells h _ _).imp .intro
  · refine .ite (fun ⟨p,q⟩ => ?_) fun _ => .pureFalse
    subst p; subst q
    exact (Tells.both (h _ _) (Tells.both (h _ _) (pairwiseTells h _ _))).imp fun ⟨x,_,b⟩ => .elim b x
  · exact .pureFalse

private theorem similarByTells (tryParts : Expr → Expr → Bool) (w : BodyAgreement θ δ) :
    ∀ n a b, Tells (similarBy tryParts δ n a b) (Agree θ a b)
  | 0,_,_ => .pureFalse
  | n+1,a,b => by
    have ih := similarByTells tryParts w n
    have w0 : Bodies θ none_ := ⟨w.closed,fun _ _ _ h => by cases h⟩
    have back : ∀ {a' b'}, Agree θ a' b' → Agree θ a' (weak none_ n a) →
        Agree θ b' (weak none_ n b) → Agree θ a b := by
      intro a' b' h p q
      exact (weakSame w0 n a).trans (p.symm.trans (h.trans (q.trans (weakSame w0 n b).symm)))
    have sh := revealAgrees w
    rw [similarBy]
    split
    · rename_i e; rw [eq_of_beq e]; exact .pureTrue (.refl _)
    refine .bind (P := True) (fun _ _ => trivial) (fun _ => ?_) .pureFalse
    simp only [ite_true]
    split
    · rename_i e; exact .pureTrue (back (.refl _) (.refl _) (by rw [eq_of_beq e]; exact .refl _))
    refine .bind (partsTells ih _ _).guard (fun p => .pureTrue (back p (.refl _) (.refl _))) ?_
    simp only [Bool.false_eq_true,ite_false]
    split
    · refine (ih _ _).imp fun h => back h ?_ ?_ <;> split <;> first | exact sh _ | exact .refl _
    · exact (ih _ _).imp fun h => back h (sh _) (.refl _)
    · exact (ih _ _).imp fun h => back h (.refl _) (sh _)
    · exact .pureFalse

/-- The comparison by names is right when it says yes. -/
theorem similarAgrees (w : BodyAgreement θ δ) : ∀ n a b, Tells (similar δ n a b) (Agree θ a b) :=
  fun n a b => .retry (similarByTells _ w n a b) (similarByTells _ w n a b)
theorem similarTells (w : Bodies θ δ) : ∀ n a b, Tells (similar δ n a b) (Agree θ a b) :=
  similarAgrees w.agrees
end

/-- What a case knows is true of `θ`. -/
structure Fits (θ : SigMap) (v : View) (c : Case) : Prop where
  names : BodyAgreement θ v.bodies
  defs : Defines θ v.w.defs
  facts : Holds θ c.facts
  equations : Holds θ c.equations

theorem byNameSame {δ l r} (w : Bodies θ δ) (h : byName δ l r = true) : Agree θ l r :=
  similarTells w 400 l r 1000 h

theorem byNameAgrees {δ l r} (w : BodyAgreement θ δ) (h : byName δ l r = true) : Agree θ l r :=
  similarAgrees w 400 l r 1000 h

theorem lookSame {v c l r l' r'} (f : Fits θ v c)
    (h : look v.bodies v.w.defs c.facts l r = .ok (true,l',r')) : Agree θ l r := by
  have cl := f.names.closed
  have facts' : Holds θ (c.facts.filter (·.1 matches .global _)) := fun x m => f.facts x (List.mem_filter.mp m).1
  unfold look at h
  dsimp only at h
  split at h
  · rename_i q
    refine (openedSame facts' l).trans (.trans ?_ (openedSame facts' r).symm)
    exact byNameAgrees f.names q
  · simp only [bindOK] at h
    obtain ⟨a,p,b,q,h⟩ := h
    have h := Except.ok.inj h
    simp only [Prod.mk.injEq] at h
    have e := eq_of_beq h.1; subst e
    exact (settleSame cl f.defs f.facts p).trans (settleSame cl f.defs f.facts q).symm

/-- A step of the reading that gave an answer. -/
theorem runBind {α β} {x : R α} {f : α → R β} {v c b c'} :
    (x >>= f) v c = .ok (b,c') ↔ ∃ a d, x v c = .ok (a,d) ∧ f a v d = .ok (b,c') := by
  change Except.bind (x v c) (fun p => f p.1 v p.2) = _ ↔ _
  cases x v c with
  | error => simp [Except.bind]
  | ok p =>
    obtain ⟨a,d⟩ := p
    exact ⟨fun h => ⟨a,d,rfl,h⟩,fun ⟨_,_,e,h⟩ => by cases e; exact h⟩

theorem runOfE {α} {x : E α} {v c a d} (h : ofE x v c = .ok (a,d)) : x = .ok a ∧ d = c := by
  cases x with
  | error => cases h
  | ok => cases h; exact ⟨rfl,rfl⟩

theorem mentionsNone (t : Expr) : Yuta.Metatheory.mentions (fun _ => false) t = false := by
  induction t using Expr.rec (motive_2 := fun xs => (xs.map (Yuta.Metatheory.mentions (fun _ => false))).any id = false)
    <;> simp_all [Yuta.Metatheory.mentions]

def opened (c : Case) := openedAt (c.facts.filter (·.1 matches .global _))

theorem equalRun {n l r v} {c : Case} :
    equal (n+1) l r v c = match look v.bodies v.w.defs c.facts l r with
    | .ok (yes,_,_) => .ok (yes,c)
    | .error m => .error (.wrong m) := rfl

theorem equalSame {n v c c' l r} (f : Fits θ v c)
    (h : equal n l r v c = .ok (true,c')) : Agree θ l r := by
  cases n with
  | zero => cases h
  | succ n =>
    rw [equalRun] at h
    split at h
    · rename_i q; cases h; exact lookSame f q
    · cases h

section
open _root_.Yuta.Typing (Sig Types Declared)
open Yuta.Admission.Many (Shows firstTy firstOrder)
variable {s : Sig} (h : Declared s) (shut : s.holes = []) {l r a b c : Expr} (e : Agree θ l r)
  (first : firstTy s.fams (firstOrder s.fams) (fun _ => false) a = true) (first' : firstTy s.fams (firstOrder s.fams) (fun _ => false) b = true)
include h shut e first first'

/-- Closed terms of data that agree show one value. -/
theorem Agree.value (j : Types s [] (θ.act l) a) (k : Types s [] (θ.act r) b) : ∃ v, Shows s.fams v (θ.act l) ∧ Shows s.fams v (θ.act r) :=
  Even.value h shut e j k first first'

/-- No closed program `c` of data tells terms apart that agree, functions among them. -/
theorem Agree.inside (j : Types s [] (Yuta.Term.subst [θ.act l] c) a) (k : Types s [] (Yuta.Term.subst [θ.act r] c) b) :
    ∃ v, Shows s.fams v (Yuta.Term.subst [θ.act l] c) ∧ Shows s.fams v (Yuta.Term.subst [θ.act r] c) :=
  Even.inside h shut e j k first first'
end

/-- How the cases of a comparison are gone through: `x` holds in this case, or
the case cannot happen, or a value is opened and every shape of it is covered. -/
inductive Covered (x : R Unit) (v : View) : Case → Prop where
  | holds : x v c = .ok r → Covered x v c
  | never : x v c = .error .never → Covered x v c
  | opened : x v c = .error (.open_ t a) → shapes t a v c = .ok (ss,d) →
      (∀ s ∈ ss, s v c = .error .impossible ∨ ∃ e, s v c = .ok ((),e)) →
      (∀ s ∈ ss, ∀ e, s v c = .ok ((),e) → Covered x v {e with next := c.next}) → Covered x v c

theorem forMOk {α} {f : α → Except Stop Unit} : ∀ {xs : List α}, xs.forM f = .ok () → ∀ x ∈ xs, f x = .ok ()
  | [],_,_,m => by cases m
  | y::ys,h,x,m => by
    change (f y >>= fun _ => ys.forM f) = _ at h
    cases q : f y with
    | error e => rw [q] at h; cases h
    | ok u =>
      rw [q] at h
      cases m with
      | head => exact q
      | tail _ m => exact forMOk (xs := ys) h x m

theorem everywhereCovers {x : R Unit} {v : View} : ∀ {n c r}, everywhere n x v c = .ok r → Covered x v c := by
  intro n
  induction n with
  | zero =>
    intro c r h
    unfold everywhere at h
    split at h
    · rename_i q; exact .holds q
    · rename_i q; exact .never q
    · cases h
    · cases h
    · cases h
  | succ n ih =>
    intro c r h
    unfold everywhere at h
    split at h
    · rename_i q; exact .holds q
    · rename_i q; exact .never q
    · cases h
    · cases h
    · rename_i t a q
      cases p : shapes t a v c with
      | error e => rw [p] at h; cases h
      | ok y =>
        obtain ⟨ss,d⟩ := y
        rw [p] at h
        cases w : ss.forM (m := Except Stop) (fun shape => match shape v c with
          | .error .impossible => return
          | .error s => throw s
          | .ok (_,s) => do let _ ← everywhere n x v {s with next := c.next}) with
        | error e =>
          have h := (congrArg (· >>= fun _ => (pure ((),c) : Except Stop (Unit × Case))) w).symm.trans h
          change Except.error e = Except.ok r at h
          cases h
        | ok _ =>
          refine .opened q p (fun s m => ?_) (fun s m e z => ?_)
          · have k := forMOk w s m
            split at k
            · rename_i z; exact .inl z
            · cases k
            · rename_i z; exact .inr ⟨_,z⟩
          · have k := forMOk w s m
            rw [z] at k
            dsimp only at k
            cases o : everywhere n x v {e with next := c.next} with
            | error e => rw [o] at k; cases k
            | ok y => exact ih o

/-- **Every case is one of those that were compared.** Take a property `P` of
cases, such as that `θ` can be extended to fit them. If opening a value always
leads from a case with `P` to one of its shapes with `P`, then `x` was compared
in some case with `P`, or `x` says that some case with `P` cannot happen. -/
theorem Covered.found {x : R Unit} {v : View} {P : Case → Prop}
    (next : ∀ c t a ss d, P c → x v c = .error (.open_ t a) → shapes t a v c = .ok (ss,d) →
      (∀ s ∈ ss, s v c = .error .impossible ∨ ∃ e, s v c = .ok ((),e)) →
      ∃ s ∈ ss, ∃ e, s v c = .ok ((),e) ∧ P {e with next := c.next}) :
    ∀ {c}, Covered x v c → P c → ∃ d, P d ∧ ((∃ r, x v d = .ok r) ∨ x v d = .error .never) := by
  intro c h
  induction h with
  | holds q => intro p; exact ⟨_,p,.inl ⟨_,q⟩⟩
  | never q => intro p; exact ⟨_,p,.inr q⟩
  | opened q w o _ ih =>
    intro p
    obtain ⟨s,m,e,k,z⟩ := next _ _ _ _ _ p q w o
    exact ih s m e k z

end Surface.Reread
#print axioms Surface.Reread.equalSame
#print axioms Surface.Reread.Agree.inside
#print axioms Surface.Reread.everywhereCovers
#print axioms Surface.Reread.Covered.found
