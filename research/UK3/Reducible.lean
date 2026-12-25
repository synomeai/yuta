import research.UK3.Strong

-- Strong normalization of the function and universe fragment of UK3, for
-- every level of the universe hierarchy at once. Types are interpreted by a
-- relation in Prop, so no Lean universe is spent per object universe.
namespace UK3
open UK2 Expr

abbrev Pred := Expr → Prop

-- Forms that never create a redex when they are eliminated.
def inert : Expr → Bool
  | .var _ | .global _ | .app .. | .split .. | .elim .. => true
  | _ => false

structure Candidate (P : Pred) : Prop where
  strong : P t → SN t
  closed : P t → Red t u → P u
  expand : inert t = true → (∀ u, Red t u → P u) → P t

theorem Candidate.many {P} (c : Candidate P) {t u} (h : P t) (r : Reds t u) : P u := by
  induction r with
  | refl => exact h
  | cons a _ ih => exact ih (c.closed h a)

theorem Candidate.var {P} (c : Candidate P) (i) : P (.var i) := c.expand rfl (fun _ r => nomatch r)

theorem strongCandidate : Candidate SN := ⟨id,SN.red,fun _ h => .intro _ h⟩

def Arrow (P : Pred) (R : Expr → Pred → Prop) : Pred :=
  fun f => ∀ x, P x → ∀ Q, R x Q → Q (.app f x)

-- S gives the members of each universe; ok says which levels may occur.
inductive Interp (S : Nat → Pred) (ok : Nat → Prop) : Expr → Pred → Prop where
  | inert : inert A = true → (∀ B, ¬ Red A B) → Interp S ok A SN
  | univ : ok k → Interp S ok (.univ k) (S k)
  | pi (R : Expr → Pred → Prop) : Interp S ok a P → (∀ x, P x → ∃ Q, R x Q) →
      (∀ x Q, R x Q → Interp S ok (UK2.subst [x] e) Q) →
      Interp S ok (.pi k b a e) (Arrow P R)
  | step : Red A B → Interp S ok B P → Interp S ok A P

section
variable {S S' : Nat → Pred} {ok ok' : Nat → Prop} {A B a e : Expr} {P Q : Pred}

theorem Interp.mono (h : Interp S ok A P) (w : ∀ k, ok k → ok' k ∧ S k = S' k) :
    Interp S' ok' A P := by
  induction h with
  | inert a b => exact .inert a b
  | univ h => rw [(w _ h).2]; exact .univ (w _ h).1
  | pi R _ t _ i j => exact .pi R i t j
  | step r _ ih => exact .step r ih

theorem Interp.back (r : Reds A B) (h : Interp S ok B P) : Interp S ok A P := by
  induction r with
  | refl => exact h
  | cons a _ ih => exact .step a (ih h)

theorem Interp.par (h : Interp S ok A P) (r : Par A B) : Interp S ok B P := by
  induction h generalizing B with
  | inert a b =>
    cases r.reds with
    | refl => exact .inert a b
    | cons x _ => exact absurd x (b _)
  | univ h => cases r; exact .univ h
  | pi R _ t _ i j =>
    cases r with
    | pi l r => exact .pi R (i l) t (fun x Q m => j x Q m (r.inst (.same [x])))
  | step s _ ih =>
    obtain ⟨_,l,k⟩ := diamond s.par r
    exact .back k.reds (ih l)

theorem Interp.star (h : Interp S ok A P) (r : Star A B) : Interp S ok B P := by
  induction r with
  | refl => exact h
  | cons a _ ih => exact ih (h.par a)

-- Conversion through a common reduct, with no typing premise on B.
theorem Interp.join (h : Interp S ok A P) (r : Join A B) : Interp S ok B P := by
  obtain ⟨_,l,k⟩ := r
  exact .back k.reds (h.star l)

theorem Interp.ofInert (h : Interp S ok A P) (i : UK3.inert A = true) (n : ∀ B, ¬ Red A B) :
    P = SN := by
  cases h with
  | inert => rfl
  | univ | pi => simp [UK3.inert] at i
  | step r => exact absurd r (n _)

theorem Interp.ofUniv {k} (h : Interp S ok (.univ k) P) : P = S k ∧ ok k := by
  cases h with
  | inert i => simp [UK3.inert] at i
  | univ h => exact ⟨rfl,h⟩
  | step r => cases r

theorem Interp.ofPi {k b} (h : Interp S ok (.pi k b a e) P) : ∃ P' R, Interp S ok a P' ∧
    (∀ x, P' x → ∃ Q, R x Q) ∧ (∀ x Q, R x Q → Interp S ok (UK2.subst [x] e) Q) ∧
    P = Arrow P' R := by
  generalize eq : Expr.pi k b a e = A at h
  induction h generalizing a e with
  | inert i => subst eq; simp [UK3.inert] at i
  | univ => cases eq
  | pi R p t q => cases eq; exact ⟨_,R,p,t,q,rfl⟩
  | step r _ ih =>
    subst eq
    cases r with
    | piL r => obtain ⟨P',R,p,q⟩ := ih rfl; exact ⟨P',R,.step r p,q⟩
    | piR r =>
      obtain ⟨P',R,p,t,q,u⟩ := ih rfl
      exact ⟨P',R,p,t,fun x Q m => .back (r.par.inst (.same [x])).reds (q x Q m),u⟩

theorem Interp.unique (h : Interp S ok A P) (k : Interp S ok A Q) : P = Q := by
  induction h generalizing Q with
  | inert i n => exact (k.ofInert i n).symm
  | univ => exact k.ofUniv.1.symm
  | pi R p t _ i j =>
    obtain ⟨P',R',p',t',q',rfl⟩ := k.ofPi
    cases i p'
    funext f
    apply propext
    constructor
    · intro h x m Q r
      obtain ⟨Q',r'⟩ := t x m
      cases j x Q' r' (q' x Q r)
      exact h x m _ r'
    · intro h x m Q r
      obtain ⟨Q',r'⟩ := t' x m
      cases j x Q r (q' x Q' r')
      exact h x m _ r'
  | step r _ ih => exact ih (k.par r.par)

theorem Interp.agree (h : Interp S ok A P) (k : Interp S ok B Q) (j : Join A B) : P = Q :=
  (h.join j).unique k

theorem argument (t : Expr) {x y} (r : Red x y) : Par (UK2.subst [x] t) (UK2.subst [y] t) :=
  (Par.same t).inst (.cons r.par .nil)

theorem Interp.candidate (h : Interp S ok A P) (c : ∀ k, ok k → Candidate (S k)) :
    Candidate P := by
  induction h with
  | inert => exact strongCandidate
  | univ h => exact c _ h
  | step _ _ ih => exact ih
  | pi R p t q cp cq =>
    refine ⟨?_,?_,?_⟩
    · intro f m
      obtain ⟨Q,r⟩ := t _ (cp.var 0)
      exact ((cq _ _ r).strong (m _ (cp.var 0) _ r)).reflect (.app · (.var 0)) .appL
    · intro f u m r x hx Q rq
      exact (cq _ _ rq).closed (m x hx Q rq) (.appL r)
    · intro f i m x hx
      have s := cp.strong hx
      induction s with
      | intro x _ ih =>
        intro Q rq
        refine (cq _ _ rq).expand rfl fun u r => ?_
        cases r with
        | beta => simp [UK3.inert] at i
        | appL r => exact m _ r x hx Q rq
        | appR r =>
          have hx' := cp.closed hx r
          obtain ⟨Q',rq'⟩ := t _ hx'
          cases ((q _ _ rq).par (argument _ r)).unique (q _ _ rq')
          exact ih _ r hx' _ rq'

theorem Candidate.beta (c : Candidate Q) {k b x} (ha : SN a) (he : SN e) (hx : SN x)
    (m : Q (UK2.subst [x] e)) : Q (.app (.lam k b a e) x) := by
  induction ha generalizing e x with
  | intro a ha ia =>
    induction he generalizing x with
    | intro e he ie =>
      induction hx with
      | intro x hx ix =>
        refine c.expand rfl fun u r => ?_
        cases r with
        | beta => exact m
        | appL r =>
          cases r with
          | lamL r => exact ia _ r (.intro _ he) (.intro _ hx) m
          | lamR r => exact ie _ r (.intro _ hx) (c.many m (r.par.inst (.same _)).reds)
        | appR r => exact ix _ r (c.many m (argument e r).reds)
end

-- Level n contains the strongly normalizing types built from levels below n.
def Level (n : Nat) : Pred := fun T =>
  SN T ∧ ∃ Q, Interp (fun k X => ∃ _ : k < n, Level k X) (· < n) T Q
termination_by n

theorem below (n) {k} (h : k < n) : (fun X => ∃ _ : k < n, Level k X) = Level k := by
  funext X; exact propext ⟨fun ⟨_,x⟩ => x,fun x => ⟨h,x⟩⟩

theorem levelIff {n T} : Level n T ↔ SN T ∧ ∃ Q, Interp Level (· < n) T Q := by
  rw [Level]
  constructor
  · rintro ⟨s,Q,h⟩; exact ⟨s,Q,h.mono fun k l => ⟨l,below n l⟩⟩
  · rintro ⟨s,Q,h⟩; exact ⟨s,Q,h.mono fun k l => ⟨l,(below n l).symm⟩⟩

theorem levelCandidate (n) : Candidate (Level n) := by
  refine ⟨fun h => (levelIff.mp h).1,?_,?_⟩
  · intro t u h r
    obtain ⟨s,Q,i⟩ := levelIff.mp h
    exact levelIff.mpr ⟨s.red r,Q,i.par r.par⟩
  · intro t i h
    refine levelIff.mpr ⟨.intro _ fun u r => (levelIff.mp (h u r)).1,?_⟩
    by_cases e : ∃ u, Red t u
    · obtain ⟨u,r⟩ := e
      obtain ⟨_,Q,q⟩ := levelIff.mp (h u r)
      exact ⟨Q,.step r q⟩
    · exact ⟨SN,.inert i fun u r => e ⟨u,r⟩⟩

-- The interpretation used for open judgments allows every level, so no
-- common bound over infinitely many instances is ever needed.
abbrev Means := Interp Level (fun _ => True)

theorem Means.candidate {A P} (h : Means A P) : Candidate P :=
  Interp.candidate h fun k _ => levelCandidate k

def Valid (s : Sub) (g : Ctx) := ∀ (i : Nat) (b : Binder), g[i]? = some b →
  ∃ P, Means (run s (lift (i+1) b.ty)) P ∧ P (s i)

def snoc (s : Sub) (x : Expr) : Sub
  | 0 => x
  | i+1 => s i

theorem snocLift (s : Sub) (x t : Expr) : run (snoc s x) (lift 1 t) = run s t := by
  rw [← runShift,runRun]; congr 1; funext i; simp [snoc]

theorem snocUp (s : Sub) (x t : Expr) :
    UK2.subst [x] (run (up s) t) = run (snoc s x) t := by
  rw [← runPlug,runRun]; congr 1; funext i
  cases i with
  | zero => simp [up,plug,snoc]
  | succ i =>
    simp only [Function.comp_apply,up,snoc]
    rw [runPlug]
    have h := cancel [x] 0 (s i)
    rw [lift_zero] at h
    exact h

theorem Valid.snoc {s g a b x P} (v : Valid s g) (h : Means (run s a) P) (m : P x) :
    Valid (UK3.snoc s x) (⟨b,a⟩::g) := by
  intro i c e
  cases i with
  | zero => cases e; exact ⟨P,by rw [Nat.zero_add,snocLift]; exact h,m⟩
  | succ i =>
    obtain ⟨Q,q,n⟩ := v i c e
    refine ⟨Q,?_,n⟩
    rw [show lift (i+1+1) c.ty = lift 1 (lift (i+1) c.ty) from (lift_add _ _ _).symm,snocLift]
    exact q

-- Terms built from universes, variables and functions. The types met along
-- the derivation are not restricted.
def functional : Expr → Bool
  | .univ _ | .var _ => true
  | .pi _ _ a t | .lam _ _ a t => functional a && functional t
  | .app f x => functional f && functional x
  | _ => false

theorem fundamental {d g t a} (j : Judges d g t a) (f : functional t = true) :
    ∀ s, Valid s g → ∃ P, Means (run s a) P ∧ P (run s t) := by
  induction j using Judges.rec
    (motive_2 := fun g seen bs xs _ => ∀ b x, seen = [] → bs = [b] → xs = [x] → functional x = true →
      ∀ s, Valid s g → ∃ P, Means (run s b.ty) P ∧ P (run s x))
    (motive_3 := fun _ _ _ _ _ => True) with
  | var e => intro s v; rw [runVar]; exact v _ _ e
  | univ =>
    rename_i l
    intro s _
    simp only [runUniv]
    exact ⟨_,.univ trivial,levelIff.mpr ⟨.intro _ fun _ r => (nomatch r),_,.univ (Nat.lt_succ_self l)⟩⟩
  | pi _ _ l r =>
    rename_i i _ u j _ _ _
    simp only [functional,Bool.and_eq_true] at f
    intro s v
    simp only [runUniv,runPi]
    obtain ⟨_,p,m⟩ := l f.1 s v
    rw [runUniv] at p
    cases p.ofUniv.1
    obtain ⟨sa,P,hp⟩ := levelIff.mp m
    have hP : Means _ P := hp.mono fun _ _ => ⟨trivial,rfl⟩
    have body : ∀ x, P x → Level j (UK2.subst [x] (run (up s) u)) := by
      intro x hx
      obtain ⟨_,q,m⟩ := r f.2 (snoc s x) (v.snoc hP hx)
      rw [runUniv] at q
      cases q.ofUniv.1
      rw [snocUp]; exact m
    refine ⟨_,.univ trivial,levelIff.mpr ⟨?_,?_⟩⟩
    · have se := (levelIff.mp (body _ (hP.candidate.var 0))).1.reflect _
        (fun r => by rw [← runPlug]; exact r.run _)
      clear body m hp hP
      generalize run s _ = a at sa
      generalize run (up s) _ = e at se
      induction sa generalizing e with
      | intro a ha ia =>
        induction se with
        | intro e he ie =>
          refine .intro _ fun u r => ?_
          cases r with
          | piL r => exact ia _ r _ (.intro _ he)
          | piR r => exact ie _ r
    · refine ⟨_,.pi (fun x Q => P x ∧ Interp Level (· < max i j) (UK2.subst [x] (run (up s) u)) Q)
        (hp.mono fun _ h => ⟨by omega,rfl⟩) ?_ fun _ _ h => h.2⟩
      intro x hx
      obtain ⟨_,Q,q⟩ := levelIff.mp (body x hx)
      exact ⟨Q,hx,q.mono fun _ h => ⟨by omega,rfl⟩⟩
  | lam _ _ l r =>
    rename_i e u _ _ _
    simp only [functional,Bool.and_eq_true] at f
    intro s v
    simp only [runPi,runLam]
    obtain ⟨_,p,m⟩ := l f.1 s v
    rw [runUniv] at p
    cases p.ofUniv.1
    obtain ⟨sa,P,hp⟩ := levelIff.mp m
    have hP : Means _ P := hp.mono fun _ _ => ⟨trivial,rfl⟩
    have body : ∀ x, P x → ∃ Q, Means (UK2.subst [x] (run (up s) u)) Q ∧
        Q (UK2.subst [x] (run (up s) e)) := by
      intro x hx
      obtain ⟨Q,q,m⟩ := r f.2 (snoc s x) (v.snoc hP hx)
      rw [snocUp,snocUp]; exact ⟨Q,q,m⟩
    refine ⟨_,.pi (fun x Q => P x ∧ Means (UK2.subst [x] (run (up s) u)) Q) hP
      (fun x hx => (body x hx).imp fun _ h => ⟨hx,h.1⟩) fun _ _ h => h.2,?_⟩
    rintro x hx Q ⟨_,q⟩
    obtain ⟨Q',q',n⟩ := body x hx
    cases q.unique q'
    obtain ⟨_,q₀,n₀⟩ := body _ (hP.candidate.var 0)
    have se := (q₀.candidate.strong n₀).reflect _ (fun r => by rw [← runPlug]; exact r.run _)
    exact q.candidate.beta sa se (hP.candidate.strong hx) n
  | app _ w _ l r =>
    simp only [functional,Bool.and_eq_true] at f
    intro s v
    obtain ⟨P,p,m⟩ := l f.1 s v
    obtain ⟨X,x,n⟩ := r _ _ rfl rfl rfl f.2 s v
    have p' := p.join (w.meaning.runBoth s)
    rw [runPi] at p'
    obtain ⟨P',R,a,t,q,rfl⟩ := p'.ofPi
    cases a.unique x
    obtain ⟨Q,hQ⟩ := t _ n
    refine ⟨Q,?_,by rw [runApp]; exact m _ n _ hQ⟩
    rw [runSub]
    exact q _ _ hQ
  | conv _ c ih =>
    intro s v
    obtain ⟨P,p,m⟩ := ih f s v
    exact ⟨P,p.join (c.meaning.runBoth s),m⟩
  | global | sigma | pack | split | fam | intro | elim => simp [functional] at f
  | nil => rename_i e _ _ _ _; cases e
  | cons _ _ i _ =>
    rename_i e₁ e₂ e₃ f s v
    subst e₁; cases e₂; cases e₃
    simpa using i f s v
  | empty | branch => trivial

-- Every type in the context is itself typed over the older entries.
inductive Formed (d : Env) : Ctx → Prop where
  | nil : Formed d []
  | cons : Formed d g → functional a = true → Judges d g a (.univ l) → Formed d (⟨b,a⟩::g)

theorem runIdentity (t : Expr) : run (fun i => .var i) t = t := by
  have h := congrFun (runShift 0) t
  simpa [lift_zero] using h

theorem Formed.valid {d g} (h : Formed d g) : ∀ k, Valid (fun i => .var (i+k)) g := by
  induction h with
  | nil => intro _ i _ e; simp at e
  | @cons _ _ _ b _ f j ih =>
    intro k
    have v := ih (k+1)
    obtain ⟨_,p,m⟩ := fundamental j f _ v
    rw [runUniv] at p
    cases p.ofUniv.1
    obtain ⟨_,P,q⟩ := levelIff.mp m
    have q' : Means _ P := q.mono fun _ _ => ⟨trivial,rfl⟩
    have e := v.snoc (b := b) q' (q'.candidate.var k)
    have eq : snoc (fun i => .var (i+(k+1))) (.var k) = fun i => .var (i+k) := by
      funext i
      cases i with
      | zero => simp [snoc]
      | succ i => simp only [snoc]; congr 1; omega
    rw [eq] at e
    exact e

theorem strongNormalization {d g t a} (w : Formed d g) (j : Judges d g t a)
    (f : functional t = true) : SN t := by
  obtain ⟨P,p,m⟩ := fundamental j f _ (w.valid 0)
  have h := p.candidate.strong m
  rwa [show (fun i => Expr.var (i+0)) = fun i => .var i from rfl,runIdentity] at h

theorem normalizes {d g t a} (w : Formed d g) (j : Judges d g t a) (f : functional t = true) :
    ∃ b u, ∀ n ≥ b, norm n t = .ok u := by
  obtain ⟨b,u,h⟩ := (strongNormalization w j f).halts
  exact ⟨b,u,fun _ le => normMonotone h le⟩

-- Stated for the actual checker, on closed requests.
theorem checkedNormalizes {d : Env} {q : Request} {t : Expr} (closed : q.ctx = [])
    (ok : q.check d t = .ok ()) (f : functional t = true) :
    ∃ b u, ∀ n ≥ b, norm n t = .ok u :=
  normalizes (closed ▸ .nil) (checkedType ok) f

#print axioms strongNormalization
#print axioms checkedNormalizes
end UK3
