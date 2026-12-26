import Yuta.Surface.Looks

/-! A reading leaves what it was given: functions that wait go on waiting, and
no equation is learned. -/
namespace Surface.Reread
open UK2 UK2.Expr UK3

def Keeps (x : R α) : Prop := ∀ v c r d, x v c = .ok (r,d) → Later c d

variable {α β : Type} {x y : R α}
theorem Quiet.keeps {A} (h : Quiet x A) : Keeps x := fun v c r d q => by cases ((h v c).1 r d q).1; exact .refl _
theorem Keeps.pure (r : α) : Keeps (pure r : R α) := fun _ _ _ _ q => by cases q; exact .refl _
theorem Keeps.stop {e} : Keeps (throw e : R α) := fun _ _ _ _ q => by cases q
theorem Keeps.wrong {p m} : Keeps (Reread.wrong p m : R α) := .stop
/-- What follows a stop is not reached. -/
theorem Keeps.wrongBind {p m} {f : α → R β} : Keeps (Reread.wrong p m >>= f) := .stop
theorem Keeps.deep_ : Keeps (tooDeep : R α) := .stop
theorem Keeps.bind {f : α → R β} (h : Keeps x) (k : ∀ r, Keeps (f r)) : Keeps (x >>= f) := fun v c r d q => by
  obtain ⟨_,_,a,b⟩ := runBind.mp q
  exact (h _ _ _ _ a).trans (k _ _ _ _ _ b)
theorem Keeps.catch_ {h : Stop → R α} (a : Keeps x) (b : ∀ e, Keeps (h e)) : Keeps (tryCatch x h) := fun v c r d q => by
  rw [runCatch] at q
  split at q
  · rename_i q'; cases q; exact a _ _ _ _ q'
  · exact b _ _ _ _ _ q
theorem Keeps.within {vars} (h : Keeps x) : Keeps (Reread.within vars x) := fun v c => h {v with vars := vars ++ v.vars} c
theorem Keeps.fresh_ (a) : Keeps (fresh a) := fun v c _ _ q => by rw [runFresh] at q; cases q; exact laterMore c a
theorem Keeps.openUp (t a) : Keeps (Reread.openUp t a : R α) := fun v c r d q => by
  unfold Reread.openUp at q
  obtain ⟨_,_,_,q⟩ := runBind.mp q
  split at q
  · cases q
  · obtain ⟨_,_,p,q⟩ := runBind.mp q; cases q
theorem Keeps.unreachable_ : Keeps (unreachable : R α) := fun v c _ _ q => by
  rcases runUnreachable (α := α) (v := v) (c := c) with e | ⟨_,e⟩ <;> rw [e] at q <;> cases q
theorem Keeps.orElse (h : Keeps x) (k : Keeps y) : Keeps (Reread.orElse x y) := .catch_ h fun e => by cases e <;> first | exact k | exact .stop
theorem Keeps.attempt (h : Keeps x) : Keeps (Reread.attempt x) := fun v c r d q => by
  rw [runAttempt] at q
  split at q
  · rename_i q'; cases q; exact h _ _ _ _ q'
  · cases q; exact .refl _
  · cases q
theorem Keeps.fitting {f : α → R β} (h : ∀ a, Keeps (f a)) : ∀ xs, Keeps (Reread.fitting xs f)
  | [] => by unfold Reread.fitting; exact .pure _
  | x::xs => by unfold Reread.fitting; exact .bind (h x).attempt fun _ => .bind (Keeps.fitting h xs) fun _ => .pure _
theorem Keeps.below {k} {x : R Expr} (_ : Keeps x) : Keeps (Reread.below (.global k) x) := fun v c r d q => by
  cases ((belowLeaves k v c x).ok _ _ q).1
  exact .refl _
theorem Keeps.outside {k} {x : R (Expr × Expr)} (_ : Keeps x) : Keeps (Reread.outside (.global k) x) := fun v c r d q => by
  cases ((outsideLeaves k v c x).ok _ _ q).1
  exact .refl _
theorem Keeps.later_ {p ps body g} : Keeps (Reread.later p ps body g) := fun v c r d q => by
  rcases laterRun q with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact .refl _
  · exact laterRegister
theorem Keeps.everywhere_ {x : R Unit} {n} : Keeps (everywhere n x) := fun _ _ _ _ q => by
  cases everywhereRestores q
  exact .refl _
/-- What follows a new constant. -/
theorem Keeps.freshBind {a} {f : Expr → R β} (h : ∀ n, Keeps (f (.global (freshName n)))) : Keeps (Reread.fresh a >>= f) := fun v c r d q => by
  obtain ⟨_,_,a,b⟩ := runBind.mp q
  rw [runFresh] at a; cases a
  exact (laterMore c _).trans (h _ _ _ _ _ b)

macro "keeps" : tactic => `(tactic| repeat first
  | with_reducible first
    | assumption | exact .wrongBind | refine Keeps.freshBind fun _ => ?_ | refine Keeps.bind ?_ fun _ => ?_
    | exact .pure _ | exact .wrong | exact .stop | refine Keeps.orElse ?_ ?_ | refine Keeps.below ?_ | refine Keeps.outside ?_ | refine Keeps.within ?_
    | refine Keeps.fitting (fun _ => ?_) _ | split
  | exact .pure _ | exact .wrong | exact .stop | exact .deep_ | exact .openUp _ _ | exact .unreachable_ | exact .later_ | exact .everywhere_ | exact (Quiet.waits _).keeps | assumption
  | exact Quiet.keeps .read | exact Quiet.keeps .get | exact Quiet.keeps (.ofE _) | exact Quiet.keeps (.settle _)
  | exact (modeOfLooks _ _ _).keeps | exact (refOfLooks _ _).keeps | exact (instNamedLooks _ _).keeps | exact (equalityLooks _ _).keeps
  | exact (equationLooks _ _ _).keeps | exact (Quiet.bindIn _ _).keeps | exact (distinctIn _ _).keeps
  | solve_by_elim
  | refine Keeps.freshBind fun _ => ?_ | refine Keeps.orElse ?_ ?_ | refine Keeps.below ?_ | refine Keeps.outside ?_ | refine Keeps.within ?_
  | refine Keeps.fitting (fun _ => ?_) _ | refine Keeps.bind ?_ fun _ => ?_ | split | dsimp only)

attribute [local irreducible] deep Reread.settle Reread.fresh Reread.openUp Reread.bindIn Reread.orElse Reread.below Reread.outside Reread.within Reread.fitting Reread.distinct equation equalityAt modeOf refOf instNamed Reread.later everywhere unreachable
structure Keep (n : Nat) : Prop where
  type : ∀ e, Keeps (type n e)
  written : ∀ e, Keeps (written n e)
  family_ : ∀ p r xs, Keeps (family_ n p r xs)
  indices : ∀ p as xs done, Keeps (indices n p as xs done)
  check : ∀ e a, Keeps (check n e a)
  params : ∀ ps law once out seen, (∀ seen, Keeps (out seen)) → Keeps (params n ps law once out seen)
  term : ∀ e want, Keeps (term n e want)
  lambda : ∀ p ps body g, Keeps (lambda n p ps body g)
  apply : ∀ p f a xs, Keeps (apply n p f a xs)
  build : ∀ p k xs want, Keeps (build n p k xs want)
  buildIn : ∀ p k xs i, Keeps (buildIn n p k xs i)
  fields : ∀ k fs xs seen, Keeps (fields n k fs xs seen)
  function : ∀ p x ts xs want, Keeps (function n p x ts xs want)
  arms : ∀ p same x a split want arms, Keeps (armsOf n p same x a split want arms)
  bindPat : ∀ q x a, Keeps (bindPat n q x a)
  bindAll : ∀ k qs xs fs seen, Keeps (bindAll n k qs xs fs seen)
  called : ∀ f x, Keeps (called n f x)
  goesOn : ∀ x, Keeps (goesOn n x)
  reached : ∀ x, Keeps (reached n x)

set_option maxHeartbeats 1000000 in
theorem keepTerm {n e want} (h1 : ∀ e, Keeps (type n e)) (h5 : ∀ e a, Keeps (check n e a)) (h7 : ∀ e want, Keeps (term n e want))
    (h8 : ∀ p ps body g, Keeps (lambda n p ps body g)) (h9 : ∀ p f a xs, Keeps (apply n p f a xs)) (h10 : ∀ p k xs want, Keeps (build n p k xs want))
    (h13 : ∀ p x ts xs want, Keeps (function n p x ts xs want)) (h14 : ∀ p same x a split want arms, Keeps (armsOf n p same x a split want arms))
    (h15 : ∀ q x a, Keeps (bindPat n q x a)) : Keeps (term (n+1) e want) := by
  unfold Reread.term
  split
  · keeps
  · keeps
  · keeps
  · keeps
  · keeps
  · keeps
  · keeps
  · keeps
  · keeps
set_option maxHeartbeats 1000000 in
theorem keep : ∀ n, Keep n
  | 0 => by constructor <;> intros <;> first | (unfold Reread.armsOf; exact .deep_) | exact .deep_
  | n+1 => by
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩ := keep n
    constructor
    · intro e; unfold Reread.type; exact .catch_ (h2 e) fun e => by cases e <;> exact .stop
    · intro e; unfold Reread.written; keeps
    · intro p r xs; unfold Reread.family_; keeps
    · intro p as xs done; unfold Reread.indices; keeps
    · intro e a; unfold Reread.check; keeps
    · intro ps law once out seen ho; unfold Reread.params; keeps
    · intro e want; exact keepTerm h1 h5 h7 h8 h9 h10 h13 h14 h15
    · intro p ps body g; unfold Reread.lambda; keeps
    · intro p f a xs; unfold Reread.apply; keeps
    · intro p k xs want; unfold Reread.build; keeps
    · intro p k xs i; unfold Reread.buildIn; keeps
    · intro k fs xs seen; unfold Reread.fields; keeps
    · intro p x ts xs want; unfold Reread.function; dsimp only
      split
      · exact .wrong
      refine Quiet.read.keeps.bind fun _ => ?_
      split
      · split
        · split
          · exact h9 _ _ _ _
          · keeps
        · refine .bind (Looks.mapM (fun t => (refOfLooks _ _).bind fun _ => ?_) _).keeps fun _ => ?_
          · split
            · exact .pure _
            · exact .wrong
          refine .bind (.fitting (fun f => .bind (h9 _ _ _ _) fun _ => ?_) _) fun _ => .bind (distinctIn _ _).keeps fun _ => ?_
          · keeps
          · keeps
      · exact .wrong
    · intro p same x a split want arms; unfold Reread.armsOf; keeps
    · intro q x a; unfold Reread.bindPat; keeps
    · intro k qs xs fs seen; unfold Reread.bindAll; keeps
    · intro f x; unfold Reread.called
      split
      · refine .bind (Quiet.settle _).keeps fun _ => ?_
        split
        · refine .bind ?_ fun _ => .pure _
          exact fun _ => Keeps.within (h8 _ _ _ _) f.view
        · exact .stop
      · exact .stop
    · intro x; unfold Reread.goesOn; keeps
    · intro x; unfold Reread.reached; keeps

#print axioms keep
end Surface.Reread
