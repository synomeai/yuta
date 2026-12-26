import Yuta.Surface.Reread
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
open UK2 UK2.Expr UK3
open OneContext.Many (erase eraseJoin eraseRun eraseLift Under)
open OneContext.Moves (Even Drop Drops)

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
  | n+1,t => .lam c .index (.univ 0) (UK2.lift 1 (skip c n t))
theorem eraseIdle (f : Needs) (c t) : erase (f.idle c t) = skip c f.types.length (erase t) := by
  unfold Needs.idle
  have : ∀ qs : List (Expr × Nat), erase (qs.foldr (fun (a,i) t => .lam c .index (UK2.subst (f.args.take i).reverse a) (UK2.lift 1 t)) t) = skip c qs.length (erase t) := by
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

theorem factsSame (cl : θ.Closed) : ∀ {facts}, Holds θ facts → ∀ t, Agree θ t (facts.foldl (fun t (x,y) => replace x y 0 t) t)
  | [],_,_ => .refl _
  | (_,_)::_,h,t => (replaceSame cl (h _ (.head _)) t 0).trans (factsSame cl (fun f m => h f (.tail _ m)) _)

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

theorem settleAtSame (cl : θ.Closed) {facts} (h : Holds θ facts) : ∀ {n t u}, settleAt facts n t = .ok u → Agree θ t u
  | 0,_,_,q => by cases q
  | n+1,t,u,q => by
    rw [settleAt,bindOK] at q
    obtain ⟨v,p,q⟩ := q
    split at q
    · cases q; exact .refl _
    · exact ((factsSame cl h t).trans (computeSame cl p)).trans (settleAtSame cl h q)

/-- **Settling a term keeps what it says**, whatever the unknown constants are. -/
theorem settleSame (cl : θ.Closed) {defs facts t u} (d : Defines θ defs) (h : Holds θ facts)
    (q : settleIn defs facts t = .ok u) : Agree θ t u := by
  rw [settleIn,bindOK] at q
  obtain ⟨a,p,q⟩ := q
  rw [bindOK] at q
  obtain ⟨b,r,q⟩ := q
  exact ((((expandSame d t).trans (computeSame cl p)).trans (unmovedAgree cl a)).trans (computeSame cl r)).trans (settleAtSame cl h q)

theorem openedSame (cl : θ.Closed) {facts} (h : Holds θ facts) : ∀ n t, Agree θ t (openedAt facts n t)
  | 0,t => .refl _
  | n+1,t => by
    rw [openedAt]
    dsimp only
    split
    · exact .refl _
    · exact (factsSame cl h t).trans (openedSame cl h n _)

/-! ### Comparing by names -/

/-- What the bodies and a view have in common. -/
structure Bodies (θ : SigMap) (δ : Names.Bodies) : Prop where
  closed : θ.Closed
  body : ∀ k i t, δ k = some (i,t) → θ.glob k = θ.act t

section
open Names (weak reveal none_ parts pairwise similar Tells)
variable {δ : Names.Bodies}
theorem Agree.reduce (cl : θ.Closed) {t u} (h : Star t u) : Agree θ t u := .of (SigMap.join cl h)

theorem weakSame (w : Bodies θ δ) : ∀ n t, Agree θ t (weak δ n t)
  | 0,t => by rw [weak]; exact .refl _
  | n+1,t => by
    have ih := weakSame w n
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
        refine .trans ?_ (ih t)
        unfold Agree
        rw [SigMap.act,w.body _ _ _ e]
        exact .refl _
      · exact .refl _
    | _ => rw [weak] <;> first | exact .refl _ | simp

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

/-- The comparison by names is right when it says yes. -/
theorem similarTells (w : Bodies θ δ) : ∀ n a b, Tells (similar δ n a b) (Agree θ a b)
  | 0,_,_ => .pureFalse
  | n+1,a,b => by
    have ih := similarTells w n
    have w0 : Bodies θ none_ := ⟨w.closed,fun _ _ _ h => by cases h⟩
    have back : ∀ {a' b'}, Agree θ a' b' → θ.act a' = θ.act (weak none_ n a) → θ.act b' = θ.act (weak none_ n b) → Agree θ a b := by
      intro a' b' h p q
      unfold Agree at h
      rw [p,q] at h
      exact (weakSame w0 n a).trans (.trans h (weakSame w0 n b).symm)
    have sh := revealSame w
    rw [similar]
    split
    · rename_i e; rw [eq_of_beq e]; exact .pureTrue (.refl _)
    refine .bind (P := True) (fun _ _ => trivial) (fun _ => ?_) .pureFalse
    simp only [ite_true]
    split
    · rename_i e; exact .pureTrue (back (.refl _) rfl (by rw [eq_of_beq e]))
    refine .bind (partsTells ih _ _) (fun p => .pureTrue (back p rfl rfl)) ?_
    simp only [Bool.false_eq_true,ite_false]
    split
    · refine (ih _ _).imp fun h => back h ?_ ?_ <;> split <;> first | exact sh _ | rfl
    · exact (ih _ _).imp fun h => back h (sh _) rfl
    · exact (ih _ _).imp fun h => back h rfl (sh _)
    · exact .pureFalse
end

/-- What a case knows is true of `θ`. -/
structure Fits (θ : SigMap) (v : View) (c : Case) : Prop where
  names : Bodies θ v.bodies
  defs : Defines θ v.w.defs
  facts : Holds θ c.facts

theorem byNameSame {δ l r} (w : Bodies θ δ) (h : byName δ l r = true) : Agree θ l r :=
  similarTells w 400 l r 1000 h

/-- The two possible tests when no waiting name remains on the right. -/
def look (bodies : Names.Bodies) (defs : List (String × Expr)) (facts : List (Expr × Expr))
    (l r : Expr) : E (Bool × Expr × Expr) := do
  let opened := openedAt (facts.filter (·.1 matches .global _)) 64
  if byName bodies (opened l) (opened r) then return (true,l,r)
  let l ← settleIn defs facts (opened l)
  let r ← settleIn defs facts (opened r)
  return (l == r,l,r)

theorem lookSame {v c l r l' r'} (f : Fits θ v c)
    (h : look v.bodies v.w.defs c.facts l r = .ok (true,l',r')) : Agree θ l r := by
  have cl := f.names.closed
  have facts' : Holds θ (c.facts.filter (·.1 matches .global _)) := fun x m => f.facts x (List.mem_filter.mp m).1
  refine (openedSame cl facts' 64 l).trans (.trans ?_ (openedSame cl facts' 64 r).symm)
  unfold look at h
  dsimp only at h
  split at h
  · rename_i q
    exact byNameSame f.names q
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

theorem mentionsNone (t : Expr) : UK3.mentions (fun _ => false) t = false := by
  induction t using Expr.rec (motive_2 := fun xs => (xs.map (UK3.mentions (fun _ => false))).any id = false)
    <;> simp_all [UK3.mentions]

def opened (c : Case) := openedAt (c.facts.filter (·.1 matches .global _)) 64

private theorem afterRead {α} (k : View → R α) (v c) : (read >>= k) v c = k v v c := rfl
private theorem afterGet {α} (k : Case → R α) (v c) : (get >>= k) v c = k c v c := rfl
private theorem afterWaits {α} (t) (k : Bool → R α) (v c) :
    (waits t >>= k) v c = k (UK3.mentions (c.waiting.map (·.name)).contains t) v c := rfl
private theorem afterSettle {α} (t) (k : Expr → R α) (v c) :
    (settle t >>= k) v c = match settleIn v.w.defs c.facts t with
      | .ok u => k u v c | .error m => .error (.wrong m) := by
  change Except.bind (ofE (settleIn v.w.defs c.facts t) v c) _ = _
  cases settleIn v.w.defs c.facts t <;> rfl

/-- No case fact can make equal search for a waiting function. -/
def QuietFacts (c : Case) : Prop :=
  ∀ f ∈ c.facts, UK3.mentions (c.waiting.map (·.name)).contains f.1 = false

theorem quietFactsOfEmpty {c : Case} (none : c.waiting = []) : QuietFacts c := by
  intro f _
  rw [none]; exact mentionsNone _

private theorem afterAsked {α} (k : List (Expr × Expr) → R α) (v c) (h : QuietFacts c) :
    (c.facts.filterM (fun (x,_) => waits x) >>= k) v c = k [] v c := by
  have aux : ∀ fs : List (Expr × Expr), (∀ f ∈ fs, UK3.mentions (c.waiting.map (·.name)).contains f.1 = false) →
      List.filterAuxM (fun f => waits f.1) fs [] v c = .ok ([],c) := by
    intro fs
    induction fs with
    | nil => intro; rfl
    | cons a fs ih =>
      intro q
      rw [List.filterAuxM,afterWaits,q a (.head _)]
      exact ih fun f m => q f (.tail _ m)
  have q : List.filterM (m := R) (fun (x,_) => waits x) c.facts v c = .ok ([],c) := by
    change Except.bind (List.filterAuxM (fun f : Expr × Expr => waits f.1) c.facts [] v c)
      (fun p => .ok (p.1.reverse,p.2)) = _
    rw [aux _ h]; rfl
  change Except.bind (List.filterM (m := R) (fun (x,_) => waits x) c.facts v c) (fun p => k p.1 v p.2) = _
  rw [q]; rfl

theorem equalQuietRun {n l r v} {c : Case}
    (facts : QuietFacts c) (quiet : UK3.mentions (c.waiting.map (·.name)).contains (opened c r) = false) :
    equal (n+1) l r v c = match look v.bodies v.w.defs c.facts l r with
      | .ok (yes,_,_) => .ok (yes,c) | .error m => .error (.wrong m) := by
  rw [equal,afterRead,afterGet]
  unfold look
  dsimp only
  split
  · rename_i yes; rw [ite_eq_left (by exact yes)]; rfl
  · rename_i no
    rw [afterGet,afterAsked _ _ _ facts,afterWaits]
    rw [ite_eq_right (by
      intro h
      exact Bool.false_ne_true (quiet.symm.trans (by simpa only [List.isEmpty_nil, Bool.not_true, Bool.or_false] using! h)))]
    rw [ite_eq_right (by exact no),afterSettle]
    cases settleIn v.w.defs c.facts (openedAt (c.facts.filter (·.1 matches .global _)) 64 l) with
    | error => rfl
    | ok x =>
      dsimp only
      rw [afterSettle]
      cases settleIn v.w.defs c.facts (openedAt (c.facts.filter (·.1 matches .global _)) 64 r) <;> rfl

/-- The opened right operand and the left sides of case facts contain no waiting names. -/
theorem equalQuiet {n v c c' l r} (f : Fits θ v c)
    (facts : QuietFacts c) (quiet : UK3.mentions (c.waiting.map (·.name)).contains (opened c r) = false)
    (h : equal n l r v c = .ok (true,c')) : Agree θ l r := by
  cases n with
  | zero => cases h
  | succ n =>
    rw [equalQuietRun facts quiet] at h
    split at h
    · rename_i q; cases h; exact lookSame f q
    · cases h

/-- **A yes means equal**, for every value of the unknown constants that fits
the case, where no `fn(...)` waits for its argument. -/
theorem equalSame {n v c c' l r} (f : Fits θ v c) (none : c.waiting = [])
    (h : equal n l r v c = .ok (true,c')) : Agree θ l r := by
  apply equalQuiet f (quietFactsOfEmpty none) _ h
  rw [none]; exact mentionsNone _

section
open _root_.Param (Sig Types Declared)
open OneContext.Many (Shows firstTy firstOrder)
variable {s : Sig} (h : Declared s) (shut : s.holes = []) {l r a b c : Expr} (e : Agree θ l r)
  (first : firstTy s.fams (firstOrder s.fams) (fun _ => false) a = true) (first' : firstTy s.fams (firstOrder s.fams) (fun _ => false) b = true)
include h shut e first first'

/-- Closed terms of data that agree show one value. -/
theorem Agree.value (j : Types s [] (θ.act l) a) (k : Types s [] (θ.act r) b) : ∃ v, Shows s.fams v (θ.act l) ∧ Shows s.fams v (θ.act r) :=
  Even.value h shut e j k first first'

/-- No closed program `c` of data tells terms apart that agree, functions among them. -/
theorem Agree.inside (j : Types s [] (UK2.subst [θ.act l] c) a) (k : Types s [] (UK2.subst [θ.act r] c) b) :
    ∃ v, Shows s.fams v (UK2.subst [θ.act l] c) ∧ Shows s.fams v (UK2.subst [θ.act r] c) :=
  Even.inside h shut e j k first first'
end

/-- How the cases of a comparison are gone through: `x` holds in this case, or
the case cannot happen, or a value is opened and every shape of it is covered. -/
inductive Covered (x : R Unit) (v : View) : Case → Prop where
  | holds : x v c = .ok r → Covered x v c
  | never : x v c = .error (.never ws) → Covered x v c
  | opened : x v c = .error (.open_ t a ws) → shapes t a v (c.keep ws) = .ok (ss,d) →
      (∀ s ∈ ss, s v (c.keep ws) = .error .impossible ∨ ∃ e, s v (c.keep ws) = .ok ((),e)) →
      (∀ s ∈ ss, ∀ e, s v (c.keep ws) = .ok ((),e) → Covered x v {e with next := c.next}) → Covered x v c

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
    · rename_i t a ws q
      dsimp only at h
      cases p : shapes t a v (c.keep ws) with
      | error e => rw [p] at h; cases h
      | ok y =>
        obtain ⟨ss,d⟩ := y
        rw [p] at h
        cases w : ss.forM (m := Except Stop) (fun shape => match shape v (c.keep ws) with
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
    (next : ∀ c t a ws ss d, P c → x v c = .error (.open_ t a ws) → shapes t a v (c.keep ws) = .ok (ss,d) →
      (∀ s ∈ ss, s v (c.keep ws) = .error .impossible ∨ ∃ e, s v (c.keep ws) = .ok ((),e)) →
      ∃ s ∈ ss, ∃ e, s v (c.keep ws) = .ok ((),e) ∧ P {e with next := c.next}) :
    ∀ {c}, Covered x v c → P c → ∃ d, P d ∧ ((∃ r, x v d = .ok r) ∨ ∃ ws, x v d = .error (.never ws)) := by
  intro c h
  induction h with
  | holds q => intro p; exact ⟨_,p,.inl ⟨_,q⟩⟩
  | never q => intro p; exact ⟨_,p,.inr ⟨_,q⟩⟩
  | opened q w o _ ih =>
    intro p
    obtain ⟨s,m,e,k,z⟩ := next _ _ _ _ _ _ p q w o
    exact ih s m e k z

end Surface.Reread
#print axioms Surface.Reread.equalQuietRun
#print axioms Surface.Reread.equalQuiet
#print axioms Surface.Reread.equalSame
#print axioms Surface.Reread.Agree.inside
#print axioms Surface.Reread.everywhereCovers
#print axioms Surface.Reread.Covered.found
