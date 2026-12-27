import Yuta.Surface.Registration
import Yuta.Surface.Coverage

/-! Provenance of the closures in a successful or interrupted reading.
An entry carries the completed trial of its residual source. There is no
choice of a denotation for its slot. -/
namespace Surface.Reread.Judgement
open UK2 UK3
open Derivation (Slots)

abbrev Table := List Reread.Waiting

/-- A registration under a fresh argument. The captured environment is
exactly the view used for the trial, before the argument was supplied. -/
inductive Origin (ws : Table) : Reread.Waiting → Prop where
  | checked {v : View} {c : Case} {k m X B g n p z ps b} :
      c.waiting = ws → settle g v c = .ok (.pi k m X B,c) →
      Covered (discard (within [(nameOf z,.global (freshName c.next),X)]
        (lambda n p ps b (UK2.subst [.global (freshName c.next)] B)))) v (c.more X) →
      Origin ws ⟨waitName ws.length,v,(c.more X).toFrame,p,z::ps,b,g⟩

inductive Trail (base : Table) : Table → Prop where
  | start : Trail base base
  | push : Trail base ws → Origin ws f → Trail base (f::ws)

variable {ws us base : Table} {α β : Type} {x y : R α} {c d : Case} {v : View}

theorem Trail.suffix (h : Trail base ws) : base <:+ ws := by
  induction h with
  | start => exact ⟨[],rfl⟩
  | push _ _ ih =>
    obtain ⟨l,rfl⟩ := ih
    exact ⟨_::l,rfl⟩

theorem Trail.slots (h : Trail [] ws) : Slots ws := by
  induction h with
  | start => exact .nil
  | push _ entry ih => cases entry; exact .push ih rfl

theorem Trail.origin {f} (h : Trail [] ws) (i : f ∈ ws) :
    ∃ old, Trail [] old ∧ Origin old f ∧ f::old <:+ ws := by
  induction h with
  | start => cases i
  | push prior entry ih =>
    cases i with
    | head => exact ⟨_,prior,entry,[],rfl⟩
    | tail _ i =>
      obtain ⟨old,a,b,l,rfl⟩ := ih i
      exact ⟨old,a,b,_::l,rfl⟩

def StopTrail (base : Table) : Stop → Prop
  | .open_ _ _ ws | .never ws => Trail base ws
  | _ => True

def ResultTrail (base : Table) : Except Stop (α × Case) → Prop
  | .ok (_,d) => Trail base d.waiting
  | .error e => StopTrail base e

def Tracks (x : R α) := ∀ v c base, Trail base c.waiting → ResultTrail base (x v c)

theorem Tracks.ok (h : Tracks x) {r} (q : x v c = .ok (r,d)) (t : Trail base c.waiting) :
    Trail base d.waiting := by
  have y := h v c _ t
  rw [q] at y
  exact y

theorem Tracks.stopped (h : Tracks x) {e} (q : x v c = .error e) (t : Trail base c.waiting) :
    StopTrail base e := by
  have y := h v c _ t
  rw [q] at y
  exact y

theorem Tracks.quiet {A} (h : Quiet x A) : Tracks x := by
  intro v c b t
  cases q : x v c with
  | ok r =>
    obtain ⟨r,d⟩ := r
    cases ((h v c).1 _ _ q).1
    exact t
  | error e =>
    obtain ⟨_,rfl⟩ := (h v c).2 _ q
    trivial

theorem Tracks.pure (r : α) : Tracks (pure r : R α) := fun _ _ _ t => t
theorem Tracks.stop {m} : Tracks (throw (.wrong m) : R α) := fun _ _ _ _ => True.intro
theorem Tracks.wrong {p m} : Tracks (Reread.wrong p m : R α) := .stop
theorem Tracks.wrongBind {p m} {f : α → R β} : Tracks (Reread.wrong p m >>= f) := .stop
theorem Tracks.deep_ : Tracks (tooDeep : R α) := .stop

theorem Tracks.bind {f : α → R β} (h : Tracks x) (k : ∀ r, Tracks (f r)) :
    Tracks (x >>= f) := by
  intro v c b t
  change ResultTrail b (Except.bind (x v c) fun p => f p.1 v p.2)
  cases q : x v c with
  | ok r => exact k r.1 v r.2 _ (h.ok q t)
  | error => exact h.stopped q t

theorem Tracks.within {vars} (h : Tracks x) : Tracks (Reread.within vars x) :=
  fun v => h {v with vars := vars ++ v.vars}

theorem Tracks.freshBind {a} {f : Expr → R β}
    (h : ∀ n, Tracks (f (.global (freshName n)))) : Tracks (Reread.fresh a >>= f) :=
  fun v c b t => h c.next v (c.more a) b t

theorem Tracks.openUp (t a) : Tracks (Reread.openUp t a : R α) := by
  intro v c b h
  cases q : (Reread.openUp t a : R α) v c with
  | ok r =>
    unfold Reread.openUp at q
    obtain ⟨_,_,_,q⟩ := runBind.mp q
    split at q
    · cases q
    obtain ⟨_,_,p,q⟩ := runBind.mp q; cases q
  | error e =>
    unfold Reread.openUp at q
    rcases runError q with q|⟨_,_,r,q⟩
    · obtain ⟨_,rfl⟩ := (Quiet.waits _ v c).2 _ q; exact True.intro
    cases (runWaits r).1
    split at q <;> cases q
    · exact True.intro
    · exact h

theorem Tracks.unreachable_ : Tracks (unreachable : R α) := fun _ _ _ t => t

theorem Tracks.orElse (h : Tracks x) (k : Tracks y) : Tracks (Reread.orElse x y) := by
  intro v c b t
  unfold Reread.orElse
  rw [runCatch]
  have g := h v c b t
  cases q : x v c <;> rw [q] at g
  · rename_i e
    cases e <;> first | exact g | exact k v c b t
  · exact g

theorem Tracks.attempt (h : Tracks x) : Tracks (Reread.attempt x) := by
  intro v c b t
  rw [runAttempt]
  have g := h v c b t
  rcases q : x v c with (_|_|_|_)|⟨r,d⟩ <;> rw [q] at g <;> first | exact g | exact t

theorem Tracks.fitting {f : α → R β} (h : ∀ a, Tracks (f a)) : ∀ xs, Tracks (Reread.fitting xs f)
  | [] => by unfold Reread.fitting; exact .pure _
  | x::xs => by unfold Reread.fitting; exact .bind (h x).attempt fun _ => .bind (Tracks.fitting h xs) fun _ => .pure _

theorem Tracks.leaves {k} {f : R β} (h : ∀ v c, ∃ A, Leaves k v c x f A) : Tracks f := by
  intro v c b t
  obtain ⟨_,ha⟩ := h v c
  rcases q : f v c with (_|⟨u,a,ws⟩|ws|_)|⟨r,d⟩
  · exact True.intro
  · cases (ha.opened _ _ _ q).1; exact t
  · exact (ha.never _ q).elim
  · exact True.intro
  · cases (ha.ok r d q).1; exact t

theorem Tracks.below {k} {f : R Expr} : Tracks (Reread.below (.global k) f) :=
  .leaves (x := f) (k := k) fun v c => ⟨_,belowLeaves k v c f⟩

theorem Tracks.written {n e} (h : Tracks (Reread.written n e)) : Tracks (type (n+1) e) := by
  intro v c b t
  rw [type,runCatch]
  have g := h v c b t
  rcases q : Reread.written n e v c with (_|_|_|_)|⟨r,d⟩ <;> rw [q] at g <;>
    first | exact g | exact True.intro


private theorem tracksTrial {k m X B g n p z ps b}
    (ty : settle g v c = .ok (.pi k m X B,c)) (trail : Trail base c.waiting) :
    ResultTrail base ((do
      everywhere 256 (discard (within [(nameOf z,.global (freshName c.next),X)]
        (lambda n p ps b (UK2.subst [.global (freshName c.next)] B))))
      later p (z::ps) b g : R (Expr × Expr)) v (c.more X)) := by
  generalize eq : (do
      everywhere 256 (discard (within [(nameOf z,.global (freshName c.next),X)]
        (lambda n p ps b (UK2.subst [.global (freshName c.next)] B))))
      later p (z::ps) b g : R (Expr × Expr)) v (c.more X) = r
  cases r with
  | error e =>
    rcases runError eq with fail|⟨_,_,_,fail⟩
    · rcases everywhereError fail with ⟨_,rfl⟩ | rfl <;> exact True.intro
    · obtain ⟨_,rfl⟩ := laterError fail; exact True.intro
  | ok pair =>
    obtain ⟨r,d⟩ := pair
    obtain ⟨_,_,all,run⟩ := runBind.mp eq
    cases everywhereRestores all
    rcases laterRun run with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact trail
    · exact trail.push (.checked rfl ty (everywhereCovers all))

theorem tracksLambda {n p z ps b g} : Tracks (lambda (n+1) p (z::ps) b g) := by
  intro v c base trail
  rw [lambda]
  change ResultTrail base (Except.bind (settle g v c) (fun a => _))
  cases ty : settle g v c with
  | error e =>
    obtain ⟨_,rfl⟩ := (Quiet.settle _ v c).2 _ ty
    exact True.intro
  | ok pair =>
    obtain ⟨u,d⟩ := pair
    cases (runSettle ty).1
    cases u <;> try exact True.intro
    rename_i k m X B
    simp only [Except.bind]
    let work := within [(nameOf z,.global (freshName c.next),X)]
      (lambda n p ps b (UK2.subst [.global (freshName c.next)] B))
    change ResultTrail base (Except.bind (outside (.global (freshName c.next)) work v (c.more X)) (fun a => _))
    have left := outsideLeaves (freshName c.next) v (c.more X) work
    cases out : outside (.global (freshName c.next)) work v (c.more X) with
    | error e =>
      cases e with
      | open_ => cases (left.opened _ _ _ out).1; exact trail
      | never => exact (left.never _ out).elim
      | _ => exact True.intro
    | ok r =>
      obtain ⟨o,d⟩ := r
      cases (left.ok _ _ out).1
      cases o with
      | none => exact tracksTrial ty trail
      | some u =>
        exact (Tracks.bind (Tracks.quiet (Quiet.bindIn _ _)) (fun _ => .pure _)) v (c.more X) _ trail


theorem _root_.Surface.Reread.Quiet.tracks {A} (h : Quiet x A) : Tracks x := .quiet h

macro "tracks" : tactic => `(tactic| repeat first
  | with_reducible first
    | assumption | exact .wrongBind | refine Tracks.freshBind fun _ => ?_ | refine Tracks.bind ?_ fun _ => ?_
    | exact .pure _ | exact .wrong | exact .stop | refine Tracks.orElse ?_ ?_ | exact Tracks.below | refine Tracks.within ?_
    | refine Tracks.fitting (fun _ => ?_) _ | split
  | exact .pure _ | exact .wrong | exact .stop | exact .deep_ | exact .openUp _ _ | exact .unreachable_ | exact (Quiet.waits _).tracks | assumption
  | exact Tracks.quiet .read | exact Tracks.quiet .get | exact Tracks.quiet (.ofE _) | exact Tracks.quiet (.settle _)
  | exact (modeOfLooks _ _ _).tracks | exact (refOfLooks _ _).tracks | exact (instNamedLooks _ _).tracks | exact (equalityLooks _ _).tracks
  | exact (equationLooks _ _ _).tracks | exact (Quiet.bindIn _ _).tracks | exact (distinctIn _ _).tracks
  | solve_by_elim
  | refine Tracks.freshBind fun _ => ?_ | refine Tracks.orElse ?_ ?_ | exact Tracks.below | refine Tracks.within ?_
  | refine Tracks.fitting (fun _ => ?_) _ | refine Tracks.bind ?_ fun _ => ?_ | split | dsimp only)

attribute [local irreducible] deep Reread.settle Reread.fresh Reread.openUp Reread.bindIn Reread.orElse Reread.below Reread.outside Reread.within Reread.fitting Reread.distinct equation equalityAt modeOf refOf instNamed Reread.later everywhere unreachable
structure TrackAll (n : Nat) : Prop where
  type : ∀ e, Tracks (type n e)
  written : ∀ e, Tracks (written n e)
  family_ : ∀ p r xs, Tracks (family_ n p r xs)
  indices : ∀ p as xs done, Tracks (indices n p as xs done)
  check : ∀ e a, Tracks (check n e a)
  params : ∀ ps law once out seen, (∀ seen, Tracks (out seen)) → Tracks (params n ps law once out seen)
  term : ∀ e want, Tracks (term n e want)
  lambda : ∀ p ps body g, Tracks (lambda n p ps body g)
  apply : ∀ p f a xs, Tracks (apply n p f a xs)
  build : ∀ p k xs want, Tracks (build n p k xs want)
  buildIn : ∀ p k xs i, Tracks (buildIn n p k xs i)
  fields : ∀ k fs xs seen, Tracks (fields n k fs xs seen)
  function : ∀ p x ts xs want, Tracks (function n p x ts xs want)
  arms : ∀ p same x a split want arms, Tracks (armsOf n p same x a split want arms)
  bindPat : ∀ q x a, Tracks (bindPat n q x a)
  bindAll : ∀ k qs xs fs seen, Tracks (bindAll n k qs xs fs seen)
  called : ∀ f x, Tracks (called n f x)
  goesOn : ∀ x, Tracks (goesOn n x)
  reached : ∀ x, Tracks (reached n x)

set_option maxHeartbeats 1000000 in
theorem trackTerm {n e want} (h1 : ∀ e, Tracks (type n e)) (h5 : ∀ e a, Tracks (check n e a)) (h7 : ∀ e want, Tracks (term n e want))
    (h8 : ∀ p ps body g, Tracks (lambda n p ps body g)) (h9 : ∀ p f a xs, Tracks (apply n p f a xs)) (h10 : ∀ p k xs want, Tracks (build n p k xs want))
    (h13 : ∀ p x ts xs want, Tracks (function n p x ts xs want)) (h14 : ∀ p same x a split want arms, Tracks (armsOf n p same x a split want arms))
    (h15 : ∀ q x a, Tracks (bindPat n q x a)) : Tracks (term (n+1) e want) := by
  unfold Reread.term
  split
  · tracks
  · tracks
  · tracks
  · tracks
  · tracks
  · tracks
  · tracks
  · tracks
  · tracks
set_option maxHeartbeats 1000000 in
theorem track : ∀ n, TrackAll n
  | 0 => by constructor <;> intros <;> first | (unfold Reread.armsOf; exact .deep_) | exact .deep_
  | n+1 => by
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩ := track n
    constructor
    · intro e; exact .written (h2 e)
    · intro e; unfold Reread.written; tracks
    · intro p r xs; unfold Reread.family_; tracks
    · intro p as xs done; unfold Reread.indices; tracks
    · intro e a; unfold Reread.check; tracks
    · intro ps law once out seen ho; unfold Reread.params; tracks
    · intro e want; exact trackTerm h1 h5 h7 h8 h9 h10 h13 h14 h15
    · intro p ps body g; cases ps with
      | nil => rw [Reread.lambda]; exact .bind (h5 _ _) fun _ => .pure _
      | cons => exact tracksLambda
    · intro p f a xs; unfold Reread.apply; tracks
    · intro p k xs want; unfold Reread.build; tracks
    · intro p k xs i; unfold Reread.buildIn; tracks
    · intro k fs xs seen; unfold Reread.fields; tracks
    · intro p x ts xs want; unfold Reread.function; dsimp only
      split
      · exact .wrong
      refine Quiet.read.tracks.bind fun _ => ?_
      split
      · split
        · split
          · exact h9 _ _ _ _
          · tracks
        · refine .bind (Looks.mapM (fun t => (refOfLooks _ _).bind fun _ => ?_) _).tracks fun _ => ?_
          · split
            · exact .pure _
            · exact .wrong
          refine .bind (.fitting (fun f => .bind (h9 _ _ _ _) fun _ => ?_) _) fun _ => .bind (distinctIn _ _).tracks fun _ => ?_
          · tracks
          · tracks
      · exact .wrong
    · intro p same x a split want arms; unfold Reread.armsOf; tracks
    · intro q x a; unfold Reread.bindPat; tracks
    · intro k qs xs fs seen; unfold Reread.bindAll; tracks
    · intro f x; unfold Reread.called
      split
      · refine .bind (Quiet.settle _).tracks fun _ => ?_
        split
        · refine .bind ?_ fun _ => .pure _
          exact fun _ => Tracks.within (h8 _ _ _ _) f.view
        · exact .stop
      · exact .stop
    · intro x; unfold Reread.goesOn; tracks
    · intro x; unfold Reread.reached; tracks

#print axioms track

end Surface.Reread.Judgement
