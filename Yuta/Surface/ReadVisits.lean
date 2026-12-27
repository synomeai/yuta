import Yuta.Surface.ReadArguments

namespace Surface.Reread.Judgement
open UK2 UK3
open _root_.Param (Sig Declared)

variable {s : Sig} {M : Marks} {L J : String → Prop} {θ η : SigMap} {v : View}
    {first c d : Case} {a t : Expr} {e : Syn} {p : Pos} {name : String} {Φ : Facts}

attribute [local irreducible] deep

abbrev Reading := Language → Facts → Context → Syn → Expr → Expr → Prop

variable {R₀ : Reading}

/-- At a successful leaf comparison reads only the facts and next binder
of the final case. The frame interpreting the result can omit private slots. -/
def LeafCheck (R₀ : Reading) (s : Sig) (M : Marks) (L : String → Prop) (θ : SigMap) (v : View)
    (c : Case) (Φ : Facts) (e : Syn) (a : Expr) : Except Stop (Expr × Case) → Prop
  | .ok (r,d) => Unused d r ∧ ∃ frame : Case, ∃ J η, d.next = frame.next ∧ d.facts = frame.facts ∧
      (∀ k, L k → J k) ∧ Ext L θ η ∧ Here s M J η v frame ∧ In J 0 r ∧
      R₀ (language s M v θ) Φ (inputs θ v.vars) e (η.act r) (θ.act a)
  | .error (.never _) => DeadEnd s v
  | .error (.open_ u b _) => TypedRequest s M v L θ c u b
  | .error _ => True

def CheckedVisit (R₀ : Reading) (s : Sig) (M : Marks) (L : String → Prop) (θ : SigMap) (v : View)
    (c : Case) (Φ : Facts) (e : Syn) (a : Expr) :=
  LeafCheck R₀ s M L θ v c Φ e a (check deep e a v c)

/-- One case analysis of a complete comparison. -/
def ComparedVisit (R₀ : Reading) (s : Sig) (M : Marks) (L : String → Prop) (θ : SigMap) (v : View)
    (c : Case) (Φ : Facts) (e : Syn) (a t : Expr) : Except Stop (Unit × Case) → Prop
  | .ok _ => ∃ u, R₀ (language s M v θ) Φ (inputs θ v.vars) e u (θ.act a) ∧
        Same (language s M v θ) Φ (θ.act a) (θ.act t) u
  | .error (.never _) => DeadEnd s v
  | .error (.open_ u b _) => TypedRequest s M v L θ c u b
  | .error _ => True

private theorem failed {x : R Unit} (fail : Quiet x (fun _ _ _ => False)) :
    ComparedVisit R₀ s M L θ v c Φ e a t (x v d) := by
  cases q : x v d with
  | ok pair => exact ((fail v d).1 _ _ q).2.elim
  | error stop =>
    obtain ⟨_,rfl⟩ := (fail v d).2 _ q
    exact True.intro

theorem CheckedVisit.compare (h : CheckedVisit R₀ s M L θ v c Φ e a)
    (ty : IsTy s (One θ) L a) (kt : In L 0 t) :
    ComparedVisit R₀ s M L θ v c Φ e a t (sameBody p name e a t v c) := by
  unfold CheckedVisit at h
  unfold sameBody
  change ComparedVisit R₀ _ _ _ _ _ _ _ _ _ _ (Except.bind (check deep e a v c) _)
  cases q : check deep e a v c with
  | error stop =>
    rw [q] at h
    cases stop <;> exact h
  | ok pair =>
    obtain ⟨r,d⟩ := pair
    rw [q] at h
    obtain ⟨free,frame,K,ξ,next,facts,live,ext,H,kr,read⟩ := h
    simp only [Except.bind]
    change ComparedVisit R₀ _ _ _ _ _ _ _ _ _ _ (Except.bind (equalAt deep a t r v d) _)
    cases cmp : equalAt deep a t r v d with
    | error stop =>
      obtain ⟨_,rfl⟩ := free.looksAt cmp
      exact True.intro
    | ok pair =>
      obtain ⟨b,f⟩ := pair
      cases b
      · simp only [Except.bind]
        split
        · contradiction
        · exact failed (Quiet.bind .read fun _ => (Quiet.settle _).bind fun _ =>
            Quiet.bind .read fun _ => (Quiet.settle _).bind fun _ => .wrong)
      · have j := ty.on (show Stays L (One θ) K (One ξ) from
          ⟨live,fun _ u => by cases u; exact ⟨_,rfl,ext⟩⟩)
        have eq := (free.comparison cmp).sound (c := frame) next facts H.made H.good
          (kt.mono live) kr j.live (j.mean ξ rfl)
        rw [ext.act ty.live,ext.act kt] at eq
        exact ⟨_,read,.ofMeets eq⟩


theorem checkedVisitOfRun
    (h : Here s M L θ v first) (sub : ∀ k, L k → J k) (ex : Ext L θ η)
    (start : Begin ⟨language s M v θ,Φ,v⟩ J η v c)
    (ka : IsTy s (One θ) L a)
    (ih : let S : Scope := ⟨language s M v θ,Φ,v⟩
          Begin S J η v c → IsTy s (One η) J a →
          Run S J η v c (check deep e a) (CheckedBody S (inputs η v.vars) e a))
    (free : ∀ r d, check deep e a v c = .ok (r,d) → Unused d r) :
    CheckedVisit Reads s M L θ v c Φ e a := by
  have ty := ka.on (show Stays L (One θ) J (One η) from
    ⟨sub,fun _ q => by cases q; exact ⟨_,rfl,ex⟩⟩)
  have checkRun := ih start ty
  rw [inputsExt ex h.made.vars] at checkRun
  unfold Run at checkRun
  unfold CheckedVisit
  cases q : check deep e a v c with
  | error stop =>
    rw [q] at checkRun
    cases stop with
    | open_ =>
      obtain ⟨f,K,ξ,same,more,ext,rest⟩ := checkRun
      exact ⟨f,K,ξ,same,fun _ i => more _ (sub _ i),ex.trans ext sub,rest⟩
    | _ => exact checkRun
  | ok pair =>
    obtain ⟨r,d⟩ := pair
    rw [q] at checkRun
    obtain ⟨K,ξ,adv,mem,read⟩ := checkRun
    have ext := ex.trans adv.ext sub
    rw [ext.act ka.live] at read
    exact ⟨free _ _ q,d,K,ξ,rfl,rfl,fun k i => adv.grow.sub k (sub k i),ext,
      adv.stage.here,mem.live,read⟩

theorem checkedFirst (h : Here s M L θ v first) (empty : first.waiting = [])
    (ka : IsTy s (One θ) L a) (named : ∀ x f, Names v x f → (x == "refl") = false)
    (rest : Rests s v e a)
    (ih : let S : Scope := ⟨language s M v θ,facts θ first.facts,v⟩
          Begin S L θ v first → IsTy s (One θ) L a →
          Run S L θ v first (check deep e a) (CheckedBody S (inputs θ v.vars) e a)) :
    CheckedVisit Reads s M L θ v first (facts θ first.facts) e a :=
  checkedVisitOfRun h (fun _ i => i) (.refl _ _) (beginBody h empty named) ka ih
    (fun r d q => .empty (rest.done first r d empty q))

theorem extractVisits {out} (D : Declared s) (full : s.holes = [])
    (H : Here s M L θ v first) (empty : first.waiting = [])
    (ka : IsTy s (One θ) L a) (kt : In L 0 t)
    (ok : everywhere 256 (sameBody p name e a t) v first = .ok out)
    (reads : ∀ {c Φ}, AtRetry s M v (sameBody p name e a t) first L θ c Φ →
      CheckedVisit Reads s M L θ v c Φ e a) :
    Reads (language s M v θ) (facts θ first.facts) (inputs θ v.vars) e (θ.act t) (θ.act a) := by
  refine fromVisits D full H empty ok ?_ ?_ ?_
  all_goals
    intros
    rename_i visit q
    have post := (reads visit).compare (p := p) (name := name) ka kt
    rw [q] at post
    exact post

#print axioms checkedVisitOfRun
#print axioms checkedFirst
#print axioms CheckedVisit.compare
#print axioms extractVisits

/-- A semantic reading can also be used for a whole body. No choice of
syntax for a captured function is needed in the verdict of a pattern. -/
def Semantic : Reading := fun D Φ Γ e t a => ∀ all home, Result D all home Φ Γ e t a

theorem CheckedVisit.semantic (h : CheckedVisit Reads s M L θ v c Φ e a) :
    CheckedVisit Semantic s M L θ v c Φ e a := by
  unfold CheckedVisit at *
  cases q : check deep e a v c with
  | error stop => rw [q] at h; cases stop <;> exact h
  | ok pair =>
    obtain ⟨r,d⟩ := pair
    rw [q] at h
    obtain ⟨free,f,J,η,n,fs,sub,ext,H,kr,read⟩ := h
    exact ⟨free,f,J,η,n,fs,sub,ext,H,kr,fun _ _ => read.sound⟩

/-- Only require the reading on visits that still have a complete subtree. -/
def VisitsRead (s : Sig) (M : Marks) :=
  ∀ {v first L θ p name e a t c Φ}, Here s M L θ v first → first.waiting = [] →
    IsTy s (One θ) L a → In L 0 t → Rests s v e a →
    (∀ x f, Names v x f → (x == "refl") = false) →
    AtRetry s M v (sameBody p name e a t) first L θ c Φ →
    Covered (sameBody p name e a t) v c → CheckedVisit Semantic s M L θ v c Φ e a

theorem semanticVisits {out} (D : Declared s) (full : s.holes = [])
    (H : Here s M L θ v first) (empty : first.waiting = [])
    (ka : IsTy s (One θ) L a) (kt : In L 0 t)
    (ok : everywhere 256 (sameBody p name e a t) v first = .ok out)
    (read : ∀ {c Φ}, AtRetry s M v (sameBody p name e a t) first L θ c Φ →
      Covered (sameBody p name e a t) v c → CheckedVisit Semantic s M L θ v c Φ e a) :
    Semantic (language s M v θ) (facts θ first.facts) (inputs θ v.vars) e (θ.act t) (θ.act a) := by
  intro all home N K ρ w _ g vals ev
  have run : ∀ {c Φ}, Covered (sameBody p name e a t) v c →
      AtRetry s M v (sameBody p name e a t) first L θ c Φ →
      At s M all K w (θ.act t) (θ.act a) := by
    intro c Φ tree visit
    have post := (read visit tree).compare (p := p) (name := name) ka kt
    induction tree generalizing Φ with
    | holds q =>
      rw [q] at post
      obtain ⟨u,sem,cmp⟩ := post
      exact At.meets (cmp.sound visit.valid) (sem all home visit.valid g vals ev)
    | never q =>
      rw [q] at post
      exact (DeadEnd.absurd D full post).elim
    | opened q plan fine sub ih =>
      rw [q] at post
      obtain ⟨Ψ,⟨b,i,z,qb,next⟩,_⟩ :=
        visit.opened D full (trackSame p name e a t) q post plan fine visit.valid
      exact ih b i z qb next ((read next (sub b i z qb)).compare ka kt)
  exact run (everywhereCovers ok) (AtRetry.initial H empty)

theorem bodiesOfVisits {all} (D : Declared s) (full : s.holes = [])
    (read : VisitsRead s M) : BodyRule s M all (Rests s) := by
  intro v first L θ p name e a t y home K N ρ w H empty ka kt ok rest seen ev
  have nm := fun x f i => (seen.knows x f i).1
  exact semanticVisits D full H empty ka kt ok (fun r => read H empty ka kt rest nm r)
    all home (factsTrue H.good.facts) (globals seen.knows) (values seen.env) ev

#print axioms semanticVisits

theorem rightOfVisits {all views m x f N w ts} (D : Declared s) (full : s.holes = [])
    (read : VisitsRead s M) (P : Program s M all views) (vw : views θ c m v) (nm : Names v x f)
    (ev : Meaning.evalAt all N m [] (.name p x ts) = some w) (K : Nat) :
    At s M all K w (θ.act (.global f.key)) (θ.act f.ty) :=
  P.rightFromBodies (bodiesOfVisits D full read) vw nm ev K

#print axioms bodiesOfVisits
#print axioms rightOfVisits
end Surface.Reread.Judgement
