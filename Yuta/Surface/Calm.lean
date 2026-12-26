import Yuta.Surface.Looks

/-! **A body without `fn(...)` meets the conditions of a comparison.** Only a
`fn(...)` can wait for its argument. Where the body has none, nothing waits when
the reading ends, and nothing waits where a case is asked for or left out. So
`Rests` holds for it, whatever the program is (`Calm.rests`). -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig)

mutual
/-- There is no `fn(...)` in it. Type arguments are only looked up. -/
def noFn : Syn → Bool
  | .known _ | .hole .. | .name .. => true
  | .call _ f xs => noFn f && noFnAll xs
  | .same _ a b => noFn a && noFn b
  | .arrow _ _ ps t => noFnParams ps && noFn t
  | .tuple _ a b => noFnParam a && noFn b
  | .lam .. => false
  | .cases _ x _ arms => noFn x && noFnArms arms
  | .bind _ _ _ none x b => noFn x && noFn b
  | .bind _ _ _ (some t) x b => noFn t && noFn x && noFn b
  | .rewrite _ _ e b => noFn e && noFn b
def noFnAll : List Syn → Bool
  | [] => true
  | x::xs => noFn x && noFnAll xs
def noFnParam : Param → Bool
  | .mk _ _ _ none => true
  | .mk _ _ _ (some t) => noFn t
def noFnParams : List Param → Bool
  | [] => true
  | x::xs => noFnParam x && noFnParams xs
def noFnArms : List (Pat × Syn) → Bool
  | [] => true
  | (_,x)::xs => noFn x && noFnArms xs
end

theorem noFnTy {a : Surface.Param} {t} (h : noFnParam a = true) (e : a.ty = some t) : noFn t = true := by
  obtain ⟨_,_,_,_ | u⟩ := a <;> cases e; simpa [noFnParam] using h

/-- Started where nothing waits, it ends or stops where nothing waits. -/
def Calm (x : R α) : Prop := ∀ v c, c.waiting = [] → (∀ r d, x v c = .ok (r,d) → d.waiting = []) ∧
  (∀ t a ws, x v c = .error (.open_ t a ws) → ws = []) ∧ ∀ ws, x v c = .error (.never ws) → ws = []

variable {α β : Type} {x y : R α}
theorem Quiet.calm {A} (h : Quiet x A) : Calm x := fun v c z =>
  ⟨fun r d q => by rw [((h v c).1 r d q).1]; exact z,fun t a ws q => (by obtain ⟨_,e⟩ := (h v c).2 _ q; cases e),
    fun ws q => (by obtain ⟨_,e⟩ := (h v c).2 _ q; cases e)⟩
theorem Calm.pure (r : α) : Calm (pure r : R α) := fun _ _ z => ⟨fun _ _ q => (by cases q; exact z),fun _ _ _ q => (by cases q),fun _ q => by cases q⟩
theorem Calm.wrong {p m} : Calm (Reread.wrong p m : R α) := fun _ _ _ => ⟨fun _ _ q => (by cases q),fun _ _ _ q => (by cases q),fun _ q => by cases q⟩
theorem Calm.stop {m} : Calm (throw (.wrong m) : R α) := fun _ _ _ => ⟨fun _ _ q => (by cases q),fun _ _ _ q => (by cases q),fun _ q => by cases q⟩
/-- What follows a stop is not reached. -/
theorem Calm.wrongBind {p m} {f : α → R β} : Calm (Reread.wrong p m >>= f) := .stop
theorem Calm.deep_ : Calm (tooDeep : R α) := .stop
theorem Calm.bind {f : α → R β} (h : Calm x) (k : ∀ r, Calm (f r)) : Calm (x >>= f) := fun v c z => by
  refine ⟨fun r d q => ?_,fun t a ws q => ?_,fun ws q => ?_⟩
  · obtain ⟨_,_,a,b⟩ := runBind.mp q
    exact (k _ _ _ ((h _ _ z).1 _ _ a)).1 _ _ b
  · rcases runError q with q | ⟨_,_,p,q⟩
    · exact (h _ _ z).2.1 _ _ _ q
    · exact (k _ _ _ ((h _ _ z).1 _ _ p)).2.1 _ _ _ q
  · rcases runError q with q | ⟨_,_,p,q⟩
    · exact (h _ _ z).2.2 _ q
    · exact (k _ _ _ ((h _ _ z).1 _ _ p)).2.2 _ q
theorem Calm.within {vars} (h : Calm x) : Calm (Reread.within vars x) := fun v c => h {v with vars := vars ++ v.vars} c
theorem Calm.fresh_ (a) : Calm (fresh a) := fun v c z => by
  rw [runFresh]; exact ⟨fun _ _ q => (by cases q; exact z),fun _ _ _ q => (by cases q),fun _ q => by cases q⟩
/-- A stop where nothing waits. -/
def Fine (e : Stop) : Prop := (∀ t a ws, e = .open_ t a ws → ws = []) ∧ ∀ ws, e = .never ws → ws = []
theorem Calm.throw_ {e} (h : Fine e) : Calm (throw e : R α) := fun _ _ _ =>
  ⟨fun _ _ q => (by cases q),fun t a ws q => (by cases q; exact h.1 _ _ _ rfl),fun ws q => (by cases q; exact h.2 _ rfl)⟩
theorem Calm.catch_ {h : Stop → R α} (a : Calm x) (b : ∀ e, Fine e → Calm (h e)) : Calm (tryCatch x h) := fun v c z => by
  rw [runCatch]
  split
  · rename_i q; exact ⟨fun _ _ e => (by cases e; exact (a _ _ z).1 _ _ q),fun _ _ _ e => (by cases e),fun _ e => by cases e⟩
  · rename_i e q
    exact b e ⟨fun _ _ _ h => (by subst h; exact (a _ _ z).2.1 _ _ _ q),fun _ h => (by subst h; exact (a _ _ z).2.2 _ q)⟩ v c z
theorem Calm.getBind {f : Case → R β} (h : ∀ c, c.waiting = [] → Calm (f c)) : Calm (get >>= f) := fun v c z => h c z v c z
theorem Calm.unreachable_ : Calm (unreachable : R α) := fun v c z => by
  rcases runUnreachable (α := α) (v := v) (c := c) with e | ⟨_,e⟩ <;> rw [e] <;>
    exact ⟨fun _ _ q => (by cases q),fun _ _ _ q => (by cases q),fun _ q => (by cases q; try exact z)⟩
theorem waitsLooks (t) : Looks (waits t) := by unfold waits; looks
theorem bindInLooks (c t) : Looks (bindIn c t) := by have := waitsLooks t; unfold bindIn; looks
theorem opensLooks (c v a) : Looks (opens c v a) := by unfold opens; looks
theorem Calm.openUp (t a) : Calm (Reread.openUp t a : R α) := by
  unfold Reread.openUp
  have := (waitsLooks a).calm
  have last : Calm (do throw (.open_ t a (← get).waiting) : R α) :=
    .getBind fun _ z => .throw_ ⟨fun _ _ _ q => (by cases q; exact z),fun _ q => (by cases q)⟩
  refine .bind ‹_› fun _ => ?_
  split
  · exact .bind .stop fun _ => last
  · exact last
theorem Calm.orElse (h : Calm x) (k : Calm y) : Calm (Reread.orElse x y) := .catch_ h fun e f => by cases e <;> first | exact k | exact .throw_ f
theorem Calm.map {f : α → β} (h : Calm x) : Calm (f <$> x) := by rw [← bind_pure_comp]; exact h.bind fun _ => .pure _
theorem Calm.attempt (h : Calm x) : Calm (Reread.attempt x) := .catch_ h.map fun e f => by cases e <;> first | exact .pure _ | exact .throw_ f
theorem Calm.fitting {f : α → R β} (h : ∀ a, Calm (f a)) : ∀ xs, Calm (Reread.fitting xs f)
  | [] => by unfold Reread.fitting; exact .pure _
  | x::xs => by unfold Reread.fitting; exact .bind (h x).attempt fun _ => .bind (Calm.fitting h xs) fun _ => .pure _
theorem Calm.leave (h : Calm x) : Calm (leaveBinder x) := fun v c z => by
  unfold leaveBinder
  cases q : x v c with
  | ok r => exact Calm.pure r.1 v c z
  | error e =>
    cases e
    · exact Calm.stop v c z
    · exact Calm.throw_ (e := .open_ _ _ c.waiting)
        ⟨fun _ _ _ e => by cases e; exact z,fun _ e => by cases e⟩ v c z
    · have g := h v c z; rw [q] at g; exact g
    · have g := h v c z; rw [q] at g; exact g

theorem Calm.reached (n t) : Calm (Reread.reached n t) := by
  cases n with
  | zero => exact .deep_
  | succ n =>
    unfold Reread.reached
    refine .bind (Quiet.settle _).calm fun u => ?_
    unfold waits
    rw [bind_assoc]
    refine .getBind fun c z => ?_
    rw [z,pure_bind]
    have h : anyGlobal (([] : List Waiting).map (·.name)).contains u = false := mentionsNone _
    rw [h]
    exact .pure _

theorem Calm.below {c} {x : R Expr} (h : Calm x) : Calm (Reread.below c x) := .catch_ (.leave (h.bind fun t => (waitsLooks t).calm.bind fun _ => by split; exact .bind .stop fun _ => .pure _; exact .pure _)) fun e f => by
  cases e
  · exact .throw_ f
  · dsimp only
    refine .bind (opensLooks _ _ _).calm fun _ => ?_
    split
    · exact .bind (.throw_ f) fun _ => .stop
    · exact .stop
  · exact .stop
  · exact .throw_ f

macro "calm" : tactic => `(tactic| repeat first
  | with_reducible first
    | assumption | exact .wrongBind | refine Calm.bind ?_ fun _ => ?_
    | exact .pure _ | exact .wrong | exact .stop | refine Calm.orElse ?_ ?_ | refine Calm.below ?_ | refine Calm.within ?_
    | refine Calm.fitting (fun _ => ?_) _ | split
  | exact .pure _ | exact .wrong | exact .stop | exact .deep_ | exact .openUp _ _ | exact .unreachable_ | exact .fresh_ _ | exact .reached _ _ | assumption
  | exact Quiet.calm .read | exact Quiet.calm .get | exact Quiet.calm (.ofE _) | exact Quiet.calm (.settle _)
  | exact (modeOfLooks _ _ _).calm | exact (refOfLooks _ _).calm | exact (instNamedLooks _ _).calm | exact (equalityLooks _ _).calm
  | exact (equationLooks _ _ _).calm | exact (bindInLooks _ _).calm | exact (distinctIn _ _).calm
  | solve_by_elim [noFnTy]
  | refine Calm.orElse ?_ ?_ | refine Calm.below ?_ | refine Calm.within ?_
  | refine Calm.fitting (fun _ => ?_) _ | refine Calm.bind ?_ fun _ => ?_ | split | dsimp only)

attribute [local irreducible] deep Reread.settle Reread.fresh Reread.openUp Reread.bindIn Reread.orElse Reread.below Reread.within Reread.fitting Reread.distinct equation equalityAt modeOf refOf instNamed unreachable
structure Calms (n : Nat) : Prop where
  type : ∀ e, noFn e = true → Calm (type n e)
  written : ∀ e, noFn e = true → Calm (written n e)
  family_ : ∀ p r xs, noFnAll xs = true → Calm (family_ n p r xs)
  indices : ∀ p as xs done, noFnAll xs = true → Calm (indices n p as xs done)
  check : ∀ e a, noFn e = true → Calm (check n e a)
  params : ∀ ps law once out seen, noFnParams ps = true → (∀ seen, Calm (out seen)) → Calm (params n ps law once out seen)
  term : ∀ e want, noFn e = true → Calm (term n e want)
  apply : ∀ p f a xs, noFnAll xs = true → Calm (apply n p f a xs)
  build : ∀ p k xs want, noFnAll xs = true → Calm (build n p k xs want)
  buildIn : ∀ p k xs i, noFnAll xs = true → Calm (buildIn n p k xs i)
  fields : ∀ k fs xs seen, noFnAll xs = true → Calm (fields n k fs xs seen)
  function : ∀ p x ts xs want, noFnAll xs = true → Calm (function n p x ts xs want)
  arms : ∀ p same x a split want arms, noFnArms arms = true → Calm (armsOf n p same x a split want arms)
  bindPat : ∀ q x a, Calm (bindPat n q x a)
  bindAll : ∀ k qs xs fs seen, Calm (bindAll n k qs xs fs seen)

set_option maxHeartbeats 1000000 in
theorem calmTerm {n e want} (no : noFn e = true) (h1 : ∀ e, noFn e = true → Calm (type n e)) (h5 : ∀ e a, noFn e = true → Calm (check n e a)) (h7 : ∀ e want, noFn e = true → Calm (term n e want))
    (h9 : ∀ p f a xs, noFnAll xs = true → Calm (apply n p f a xs)) (h10 : ∀ p k xs want, noFnAll xs = true → Calm (build n p k xs want))
    (h13 : ∀ p x ts xs want, noFnAll xs = true → Calm (function n p x ts xs want)) (h14 : ∀ p same x a split want arms, noFnArms arms = true → Calm (armsOf n p same x a split want arms))
    (h15 : ∀ q x a, Calm (bindPat n q x a)) : Calm (term (n+1) e want) := by
  have nil : noFnAll [] = true := rfl
  unfold Reread.term
  split
  · calm
  all_goals try simp only [noFn,Bool.and_eq_true] at no
  · have one : ∀ {x : Syn}, noFnAll [x] = true → noFn x = true := fun h => by simpa [noFnAll] using h
    have no := no.2
    calm
  · obtain ⟨_,_⟩ := no; calm
  · rename_i t _ _
    cases t <;> simp only [noFn,Bool.and_eq_true] at no
    · obtain ⟨_,_⟩ := no; calm
    · obtain ⟨⟨_,_⟩,_⟩ := no; calm
  · obtain ⟨_,_⟩ := no; calm
  · cases no
  · obtain ⟨_,_⟩ := no; calm
  · obtain ⟨_,_⟩ := no; calm
  · calm

set_option maxHeartbeats 1000000 in
theorem calms : ∀ n, Calms n
  | 0 => by constructor <;> intros <;> first | (unfold Reread.armsOf; exact .deep_) | exact .deep_
  | n+1 => by
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h9,h10,h11,h12,h13,h14,h15,h16⟩ := calms n
    have nil : noFnAll [] = true := rfl
    constructor
    · intro e no; unfold Reread.type; exact .catch_ (h2 e no) fun e f => by cases e <;> first | exact .stop | exact .throw_ f
    · intro e no; unfold Reread.written; dsimp only
      split
      all_goals try simp only [noFn,Bool.and_eq_true] at no
      · obtain ⟨_,_⟩ := no; calm
      · obtain ⟨_,_⟩ := no; calm
      · obtain ⟨_,_⟩ := no; calm
      · obtain ⟨_,_⟩ := no; calm
      · calm
      · calm
    · intro p r xs no; unfold Reread.family_; calm
    · intro p as xs done no; unfold Reread.indices; split <;> (try simp only [noFnAll,Bool.and_eq_true] at no) <;> (try obtain ⟨_,_⟩ := no) <;> calm
    · intro e a no; unfold Reread.check; calm
    · intro ps law once out seen no ho; unfold Reread.params; split <;> (try simp only [noFnParams,Bool.and_eq_true] at no) <;> (try obtain ⟨_,_⟩ := no) <;> calm
    · intro e want no; exact calmTerm no h1 h5 h7 h9 h10 h13 h14 h15
    · intro p f a xs no; unfold Reread.apply; split <;> (try simp only [noFnAll,Bool.and_eq_true] at no) <;> (try obtain ⟨_,_⟩ := no) <;> calm
    · intro p k xs want no; unfold Reread.build; calm
    · intro p k xs i no; unfold Reread.buildIn; calm
    · intro k fs xs seen no; unfold Reread.fields; split <;> (try simp only [noFnAll,Bool.and_eq_true] at no) <;> (try obtain ⟨_,_⟩ := no) <;> calm
    · intro p x ts xs want no; unfold Reread.function; dsimp only
      split
      · exact .wrong
      refine Quiet.read.calm.bind fun _ => ?_
      split
      · split
        · split
          · exact h9 _ _ _ _ no
          · calm
        · refine .bind (Looks.mapM (fun t => (refOfLooks _ _).bind fun _ => ?_) _).calm fun _ => ?_
          · split
            · exact .pure _
            · exact .wrong
          refine .bind (.fitting (fun f => .bind (h9 _ _ _ _ no) fun _ => ?_) _) fun _ => .bind (distinctIn _ _).calm fun _ => ?_
          · calm
          · calm
      · exact .wrong
    · intro p same x a split want arms no; unfold Reread.armsOf
      cases arms with
      | nil => calm
      | cons a _ => obtain ⟨_,_⟩ := a; simp only [noFnArms,Bool.and_eq_true] at no; obtain ⟨_,_⟩ := no; calm
    · intro q x a; unfold Reread.bindPat; calm
    · intro k qs xs fs seen; unfold Reread.bindAll; calm

/-- **Nothing waits in a body without `fn(...)`.** -/
theorem Calm.rests {s : Sig} {body : Syn} (no : noFn body = true) (v : View) (a : Expr) : Rests s v body a := by
  have h := (calms deep).check body a no v
  have none_ : Filled s [] := fun _ h => by cases h
  exact ⟨fun c u b ws z q => (h c z).2.1 _ _ _ q ▸ none_,fun c ws z q => (h c z).2.2 _ q ▸ none_,fun c r d z q => (h c z).1 _ _ q⟩
#print axioms Calm.rests
end Surface.Reread
