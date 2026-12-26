import Yuta.Kernel.UK3.Strong

-- Types are interpreted as sets of strongly normalizing terms, for every
-- level of the universe hierarchy at once. The interpretation is a relation
-- in Prop, so no Lean universe is spent per object universe.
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

-- The type annotation of a pair is tracked, because the type of a pair
-- elimination mentions the pair together with that annotation.
def Both (T : Expr) (P : Pred) (R : Expr → Pred → Prop) : Pred :=
  fun t => SN t ∧ ∀ s x y, Reds t (.pack s x y) → Join s T ∧ P x ∧ ∀ Q, R x Q → Q y

-- The meaning of declared families. Universes contain only known ones, while
-- a local context may also mention the family that is being declared.
structure Model where
  known : String → Prop
  data : String → List Expr → Pred
  index : String → List Expr → Prop

structure Model.Good (M : Model) : Prop where
  candidate : ∀ key xs, Candidate (M.data key xs)
  stable : ∀ {key xs ys}, Join (.fam key xs) (.fam key ys) → M.data key xs = M.data key ys
  index : ∀ {key xs ys}, M.index key xs → Pars xs ys → M.index key ys

-- S gives the members of each universe; ok and kn say which levels and
-- which families may occur.
inductive Interp (M : Model) (S : Nat → Pred) (ok : Nat → Prop) (kn : String → Prop) :
    Expr → Pred → Prop where
  | inert : inert A = true → (∀ B, ¬ Red A B) → Interp M S ok kn A SN
  | univ : ok k → Interp M S ok kn (.univ k) (S k)
  | pi (R : Expr → Pred → Prop) : Interp M S ok kn a P → (∀ x, P x → ∃ Q, R x Q) →
      (∀ x Q, R x Q → Interp M S ok kn (UK2.subst [x] e) Q) →
      Interp M S ok kn (.pi k b a e) (Arrow P R)
  | sigma (R : Expr → Pred → Prop) : Interp M S ok kn a P → (∀ x, P x → ∃ Q, R x Q) →
      (∀ x Q, R x Q → Interp M S ok kn (UK2.subst [x] e) Q) →
      Interp M S ok kn (.sigma b c a e) (Both (.sigma b c a e) P R)
  | fam : kn key → M.index key xs → Interp M S ok kn (.fam key xs) (M.data key xs)
  | step : Red A B → Interp M S ok kn B P → Interp M S ok kn A P

section
variable {M N : Model} {S S' : Nat → Pred} {ok ok' : Nat → Prop} {kn kn' : String → Prop} {A B a e : Expr} {P Q : Pred}

theorem Interp.mono (h : Interp M S ok kn A P) (w : ∀ k, ok k → ok' k ∧ S k = S' k)
    (z : ∀ k, kn k → kn' k ∧ M.data k = N.data k ∧ M.index k = N.index k) :
    Interp N S' ok' kn' A P := by
  induction h with
  | inert a b => exact .inert a b
  | univ h => rw [(w _ h).2]; exact .univ (w _ h).1
  | pi R _ t _ i j => exact .pi R i t j
  | sigma R _ t _ i j => exact .sigma R i t j
  | fam h i => obtain ⟨a,b,c⟩ := z _ h; rw [b]; exact .fam a (c ▸ i)
  | step r _ ih => exact .step r ih

theorem Interp.back (r : Reds A B) (h : Interp M S ok kn B P) : Interp M S ok kn A P := by
  induction r with
  | refl => exact h
  | cons a _ ih => exact .step a (ih h)

theorem Both.agree {T T' : Expr} (h : Join T T') (P : Pred) (R : Expr → Pred → Prop) :
    Both T P R = Both T' P R := by
  have : ∀ {T T'}, Join T T' → ∀ t, Both T P R t → Both T' P R t := fun j t h =>
    ⟨h.1,fun s x y r => ⟨(h.2 s x y r).1.trans j,(h.2 s x y r).2⟩⟩
  funext t; exact propext ⟨this h t,this h.symm t⟩

theorem Interp.par (good : M.Good) (h : Interp M S ok kn A P) (r : Par A B) : Interp M S ok kn B P := by
  induction h generalizing B with
  | inert a b =>
    cases r.reds with
    | refl => exact .inert a b
    | cons x _ => exact absurd x (b _)
  | univ h => cases r; exact .univ h
  | pi R _ t _ i j =>
    cases r with
    | pi l r => exact .pi R (i l) t (fun x Q m => j x Q m (r.inst (.same [x])))
  | sigma R _ t _ i j =>
    rw [Both.agree r.join]
    cases r with
    | sigma l r => exact .sigma R (i l) t (fun x Q m => j x Q m (r.inst (.same [x])))
  | fam h i =>
    rename_i key _
    cases r with
    | fam r => rw [good.stable (key := key) (Par.fam r).join]; exact .fam h (good.index i r)
  | step s _ ih =>
    obtain ⟨_,l,k⟩ := diamond s.par r
    exact .back k.reds (ih l)

theorem Interp.star (good : M.Good) (h : Interp M S ok kn A P) (r : Star A B) : Interp M S ok kn B P := by
  induction r with
  | refl => exact h
  | cons a _ ih => exact ih (h.par good a)

-- Conversion through a common reduct, with no typing premise on B.
theorem Interp.join (good : M.Good) (h : Interp M S ok kn A P) (r : Join A B) : Interp M S ok kn B P := by
  obtain ⟨_,l,k⟩ := r
  exact .back k.reds (h.star good l)

theorem Interp.ofInert (h : Interp M S ok kn A P) (i : UK3.inert A = true) (n : ∀ B, ¬ Red A B) :
    P = SN := by
  cases h with
  | inert => rfl
  | univ | pi | sigma | fam => simp [UK3.inert] at i
  | step r => exact absurd r (n _)

theorem Interp.ofUniv {k} (h : Interp M S ok kn (.univ k) P) : P = S k ∧ ok k := by
  cases h with
  | inert i => simp [UK3.inert] at i
  | univ h => exact ⟨rfl,h⟩
  | step r => cases r

theorem Interp.ofPi {k b} (h : Interp M S ok kn (.pi k b a e) P) : ∃ P' R, Interp M S ok kn a P' ∧
    (∀ x, P' x → ∃ Q, R x Q) ∧ (∀ x Q, R x Q → Interp M S ok kn (UK2.subst [x] e) Q) ∧
    P = Arrow P' R := by
  generalize eq : Expr.pi k b a e = A at h
  induction h generalizing a e with
  | inert i => subst eq; simp [UK3.inert] at i
  | univ | sigma | fam => cases eq
  | pi R p t q => cases eq; exact ⟨_,R,p,t,q,rfl⟩
  | step r _ ih =>
    subst eq
    cases r with
    | piL r => obtain ⟨P',R,p,q⟩ := ih rfl; exact ⟨P',R,.step r p,q⟩
    | piR r =>
      obtain ⟨P',R,p,t,q,u⟩ := ih rfl
      exact ⟨P',R,p,t,fun x Q m => .back (r.par.inst (.same [x])).reds (q x Q m),u⟩

theorem Interp.ofSigma {b c} (h : Interp M S ok kn (.sigma b c a e) P) : ∃ P' R, Interp M S ok kn a P' ∧
    (∀ x, P' x → ∃ Q, R x Q) ∧ (∀ x Q, R x Q → Interp M S ok kn (UK2.subst [x] e) Q) ∧
    P = Both (.sigma b c a e) P' R := by
  generalize eq : Expr.sigma b c a e = A at h
  induction h generalizing a e with
  | inert i => subst eq; simp [UK3.inert] at i
  | univ | pi | fam => cases eq
  | sigma R p t q => cases eq; exact ⟨_,R,p,t,q,rfl⟩
  | step r _ ih =>
    subst eq
    have j := r.par.join
    cases r with
    | sigmaL r =>
      obtain ⟨P',R,p,t,q,u⟩ := ih rfl
      exact ⟨P',R,.step r p,t,q,u.trans (Both.agree j.symm _ _)⟩
    | sigmaR r =>
      obtain ⟨P',R,p,t,q,u⟩ := ih rfl
      exact ⟨P',R,p,t,fun x Q m => .back (r.par.inst (.same [x])).reds (q x Q m),
        u.trans (Both.agree j.symm _ _)⟩

theorem Interp.ofFam (good : M.Good) {key xs} (h : Interp M S ok kn (.fam key xs) P) :
    P = M.data key xs ∧ kn key ∧ ∃ ys, Star (.fam key xs) (.fam key ys) ∧ M.index key ys := by
  generalize eq : Expr.fam key xs = A at h
  induction h generalizing xs with
  | inert i => subst eq; simp [UK3.inert] at i
  | univ | pi | sigma => cases eq
  | fam h i => cases eq; exact ⟨rfl,h,_,.refl,i⟩
  | step r _ ih =>
    subst eq
    have j := r.par
    cases r with
    | fam r =>
      obtain ⟨p,k,ys,s,i⟩ := ih rfl
      exact ⟨p.trans (good.stable j.join.symm),k,ys,.cons j s,i⟩

theorem Interp.unique (good : M.Good) (h : Interp M S ok kn A P) (k : Interp M S ok kn A Q) : P = Q := by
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
  | fam => exact (k.ofFam good).1.symm
  | sigma R p t _ i j =>
    obtain ⟨P',R',p',t',q',rfl⟩ := k.ofSigma
    cases i p'
    funext f
    apply propext
    constructor
    · refine fun h => ⟨h.1,fun s x y r => ⟨(h.2 s x y r).1,(h.2 s x y r).2.1,fun Q rq => ?_⟩⟩
      obtain ⟨_,m,n⟩ := h.2 s x y r
      obtain ⟨Q',r'⟩ := t x m
      cases j x Q' r' (q' x Q rq)
      exact n _ r'
    · refine fun h => ⟨h.1,fun s x y r => ⟨(h.2 s x y r).1,(h.2 s x y r).2.1,fun Q rq => ?_⟩⟩
      obtain ⟨_,m,n⟩ := h.2 s x y r
      obtain ⟨Q',r'⟩ := t' x m
      cases j x Q rq (q' x Q' r')
      exact n _ r'
  | step r _ ih => exact ih (k.par good r.par)

theorem Interp.agree (good : M.Good) (h : Interp M S ok kn A P) (k : Interp M S ok kn B Q) (j : Join A B) : P = Q :=
  (h.join good j).unique good k

theorem argument (t : Expr) {x y} (r : Red x y) : Par (UK2.subst [x] t) (UK2.subst [y] t) :=
  (Par.same t).inst (.cons r.par .nil)

theorem Interp.candidate (good : M.Good) (h : Interp M S ok kn A P) (c : ∀ k, ok k → Candidate (S k)) :
    Candidate P := by
  induction h with
  | inert => exact strongCandidate
  | univ h => exact c _ h
  | step _ _ ih => exact ih
  | fam => exact good.candidate _ _
  | sigma R p t q cp cq =>
    refine ⟨fun h => h.1,fun h r => ⟨h.1.red r,fun s x y w => h.2 s x y (.cons r w)⟩,?_⟩
    intro f i m
    refine ⟨.intro _ fun u r => (m u r).1,fun s x y r => ?_⟩
    cases r with
    | refl => simp [UK3.inert] at i
    | cons r w => exact (m _ r).2 s x y w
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
          cases ((q _ _ rq).par good (argument _ r)).unique good (q _ _ rq')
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

-- Level n contains the strongly normalizing types built from known families
-- and from levels below n.
def Level (M : Model) (n : Nat) : Pred := fun T =>
  SN T ∧ ∃ Q, Interp M (fun k X => ∃ _ : k < n, Level M k X) (· < n) M.known T Q
termination_by n

theorem below (M n) {k} (h : k < n) : (fun X => ∃ _ : k < n, Level M k X) = Level M k := by
  funext X; exact propext ⟨fun ⟨_,x⟩ => x,fun x => ⟨h,x⟩⟩

theorem levelIff {M : Model} {n T} :
    Level M n T ↔ SN T ∧ ∃ Q, Interp M (Level M) (· < n) M.known T Q := by
  rw [Level]
  constructor
  · rintro ⟨s,Q,h⟩; exact ⟨s,Q,h.mono (fun k l => ⟨l,below M n l⟩) fun _ k => ⟨k,rfl,rfl⟩⟩
  · rintro ⟨s,Q,h⟩; exact ⟨s,Q,h.mono (fun k l => ⟨l,(below M n l).symm⟩) fun _ k => ⟨k,rfl,rfl⟩⟩

section
variable {M : Model} (good : M.Good)
include good

theorem levelCandidate (n) : Candidate (Level M n) := by
  refine ⟨fun h => (levelIff.mp h).1,?_,?_⟩
  · intro t u h r
    obtain ⟨s,Q,i⟩ := levelIff.mp h
    exact levelIff.mpr ⟨s.red r,Q,i.par good r.par⟩
  · intro t i h
    refine levelIff.mpr ⟨.intro _ fun u r => (levelIff.mp (h u r)).1,?_⟩
    by_cases e : ∃ u, Red t u
    · obtain ⟨u,r⟩ := e
      obtain ⟨_,Q,q⟩ := levelIff.mp (h u r)
      exact ⟨Q,.step r q⟩
    · exact ⟨SN,.inert i fun u r => e ⟨u,r⟩⟩

end

-- The interpretation used for open judgments allows every level and every
-- family, so no common bound over infinitely many instances is needed.
abbrev Means (M : Model) := Interp M (Level M) (fun _ => True) (fun _ => True)

theorem Means.candidate {M : Model} (good : M.Good) {A P} (h : Means M A P) : Candidate P :=
  Interp.candidate good h fun k _ => levelCandidate good k

theorem Level.means {M : Model} {n T} (h : Level M n T) : SN T ∧ ∃ P, Means M T P ∧
    ∀ m, n ≤ m → Interp M (Level M) (· < m) M.known T P := by
  obtain ⟨s,P,p⟩ := levelIff.mp h
  exact ⟨s,P,p.mono (fun _ _ => ⟨trivial,rfl⟩) (fun _ _ => ⟨trivial,rfl,rfl⟩),
    fun m le => p.mono (fun k (l : k < n) => ⟨Nat.lt_of_lt_of_le l le,rfl⟩) (fun _ k => ⟨k,rfl,rfl⟩)⟩
end UK3
