import Yuta.Kernel.Parameters.Meaning

/-! Types as sets of strongly normalizing terms, with families that have
parameters. A family type is read through the readings of its fields. -/
namespace Param
open UK2 UK3 Expr

/-- The family whose fields are being checked: a type with given members. -/
structure Hole where
  valid : List Expr → Prop := fun _ => False
  data : List Expr → Pred := fun _ => SN

structure Hole.Good (H : Hole) : Prop where
  candidate : ∀ xs, Candidate (H.data xs)
  stable : ∀ {xs ys}, Meet xs ys → H.data xs = H.data ys
  par : ∀ {xs ys}, H.valid xs → Pars xs ys → H.valid ys

theorem noHole : Hole.Good {} := ⟨fun _ => strongCandidate,fun _ => rfl,fun h => h.elim⟩

inductive Interp (T : Table) (H : Hole) (S : Nat → Pred) (ok : Nat → Prop) : Expr → Pred → Prop where
  | inert : UK3.inert A = true → (∀ B, ¬ Red A B) → Interp T H S ok A SN
  | univ : ok k → Interp T H S ok (.univ k) (S k)
  | pi (R : Rel) : Interp T H S ok a P → (∀ x, P x → ∃ Q, R x Q) →
      (∀ x Q, R x Q → Interp T H S ok (UK2.subst [x] e) Q) → Interp T H S ok (.pi k b a e) (Arrow P R)
  | sigma (R : Rel) : Interp T H S ok a P → (∀ x, P x → ∃ Q, R x Q) →
      (∀ x Q, R x Q → Interp T H S ok (UK2.subst [x] e) Q) → Interp T H S ok (.sigma b c a e) (Both (.sigma b c a e) P R)
  | hole : H.valid xs → Interp T H S ok (.fam self xs) (H.data xs)
  | fam (I : Rel) : T.find key = some f → key ≠ self → Tame I → (∀ A P, I A P → Interp T H S ok A P) →
      Shape f.params I key f.shape xs → Interp T H S ok (.fam key xs) (Data f.params I key f.shape xs)
  | step : Red A B → Interp T H S ok B P → Interp T H S ok A P

section
variable {T : Table} {H K : Hole} {S S' : Nat → Pred} {ok ok' : Nat → Prop} {A B a e : Expr} {P Q : Pred}

theorem Interp.mono (h : Interp T H S ok A P) (w : ∀ k, ok k → ok' k ∧ S k = S' k)
    (z : ∀ xs, H.valid xs → K.valid xs ∧ H.data xs = K.data xs) : Interp T K S' ok' A P := by
  induction h with
  | inert a b => exact .inert a b
  | univ h => rw [(w _ h).2]; exact .univ (w _ h).1
  | pi R _ t _ i j => exact .pi R i t j
  | sigma R _ t _ i j => exact .sigma R i t j
  | hole v => rw [(z _ v).2]; exact .hole (z _ v).1
  | fam I a b c _ s ih => exact .fam I a b c ih s
  | step r _ ih => exact .step r ih

theorem Interp.back (r : Reds A B) (h : Interp T H S ok B P) : Interp T H S ok A P := by
  induction r with
  | refl => exact h
  | cons a _ ih => exact .step a (ih h)

theorem Interp.par (good : H.Good) (h : Interp T H S ok A P) (r : Par A B) : Interp T H S ok B P := by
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
  | hole v => cases r with | fam r => rw [good.stable (Pars.meet r)]; exact .hole (good.par v r)
  | fam I a b c d s _ => cases r with | fam r => rw [dataStable (Pars.meet r)]; exact .fam I a b c d (Shape.par c s r)
  | step s _ ih =>
    obtain ⟨_,l,k⟩ := diamond s.par r
    exact .back k.reds (ih l)

theorem Interp.star (good : H.Good) (h : Interp T H S ok A P) (r : Star A B) : Interp T H S ok B P := by
  induction r with
  | refl => exact h
  | cons a _ ih => exact ih (h.par good a)

-- Conversion through a common reduct, with no typing premise on B.
theorem Interp.join (good : H.Good) (h : Interp T H S ok A P) (r : Join A B) : Interp T H S ok B P := by
  obtain ⟨_,l,k⟩ := r
  exact .back k.reds (h.star good l)

theorem Interp.ofInert (h : Interp T H S ok A P) (i : UK3.inert A = true) (n : ∀ B, ¬ Red A B) :
    P = SN := by
  cases h with
  | inert => rfl
  | univ | pi | sigma | fam | hole => simp [UK3.inert] at i
  | step r => exact absurd r (n _)

theorem Interp.ofUniv {k} (h : Interp T H S ok (.univ k) P) : P = S k ∧ ok k := by
  cases h with
  | inert i => simp [UK3.inert] at i
  | univ h => exact ⟨rfl,h⟩
  | step r => cases r

theorem Interp.ofPi {k b} (h : Interp T H S ok (.pi k b a e) P) : ∃ P' R, Interp T H S ok a P' ∧
    (∀ x, P' x → ∃ Q, R x Q) ∧ (∀ x Q, R x Q → Interp T H S ok (UK2.subst [x] e) Q) ∧
    P = Arrow P' R := by
  generalize eq : Expr.pi k b a e = A at h
  induction h generalizing a e with
  | inert i => subst eq; simp [UK3.inert] at i
  | univ | sigma | fam | hole => cases eq
  | pi R p t q => cases eq; exact ⟨_,R,p,t,q,rfl⟩
  | step r _ ih =>
    subst eq
    cases r with
    | piL r => obtain ⟨P',R,p,q⟩ := ih rfl; exact ⟨P',R,.step r p,q⟩
    | piR r =>
      obtain ⟨P',R,p,t,q,u⟩ := ih rfl
      exact ⟨P',R,p,t,fun x Q m => .back (r.par.inst (.same [x])).reds (q x Q m),u⟩

theorem Interp.ofSigma {b c} (h : Interp T H S ok (.sigma b c a e) P) : ∃ P' R, Interp T H S ok a P' ∧
    (∀ x, P' x → ∃ Q, R x Q) ∧ (∀ x Q, R x Q → Interp T H S ok (UK2.subst [x] e) Q) ∧
    P = Both (.sigma b c a e) P' R := by
  generalize eq : Expr.sigma b c a e = A at h
  induction h generalizing a e with
  | inert i => subst eq; simp [UK3.inert] at i
  | univ | pi | fam | hole => cases eq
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

theorem Interp.ofHole (good : H.Good) {xs} (h : Interp T H S ok (.fam self xs) P) :
    P = H.data xs ∧ ∃ ys, Meet xs ys ∧ H.valid ys := by
  generalize eq : Expr.fam self xs = A at h
  induction h generalizing xs with
  | inert i => subst eq; simp [UK3.inert] at i
  | univ | pi | sigma => cases eq
  | hole h => cases eq; exact ⟨rfl,_,.refl _,h⟩
  | fam _ _ b => cases eq; exact absurd rfl b
  | step r _ ih =>
    subst eq
    have j := r.par
    cases j with
    | fam p =>
      obtain ⟨e,ys,m,v⟩ := ih rfl
      exact ⟨e.trans (good.stable (Pars.meet p)).symm,ys,(Pars.meet p).trans m,v⟩

theorem Interp.ofFam {key xs} (ne : key ≠ self) (h : Interp T H S ok (.fam key xs) P) :
    ∃ f I ys, T.find key = some f ∧ Tame I ∧ (∀ A P, I A P → Interp T H S ok A P) ∧ Meet xs ys ∧
      Shape f.params I key f.shape ys ∧ P = Data f.params I key f.shape xs := by
  generalize eq : Expr.fam key xs = A at h
  induction h generalizing xs with
  | inert i => subst eq; simp [UK3.inert] at i
  | univ | pi | sigma => cases eq
  | hole => cases eq; exact absurd rfl ne
  | fam I a _ c d s => cases eq; exact ⟨_,I,_,a,c,d,.refl _,s,rfl⟩
  | step r _ ih =>
    subst eq
    have j := r.par
    cases j with
    | fam p =>
      obtain ⟨f,I,ys,a,c,d,m,s,e⟩ := ih rfl
      exact ⟨f,I,ys,a,c,d,(Pars.meet p).trans m,s,e.trans (dataStable (Pars.meet p)).symm⟩

theorem Interp.unique (good : H.Good) (h : Interp T H S ok A P) (k : Interp T H S ok A Q) : P = Q := by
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
  | hole => exact (k.ofHole good).1.symm
  | @fam _ f xs I a ne c d s ih =>
    obtain ⟨f',J,ys,a',c',d',m,s',rfl⟩ := k.ofFam ne
    cases a.symm.trans a'
    obtain ⟨ps,F,g⟩ := s
    obtain ⟨qs,G,g'⟩ := s'
    have e := (m.symm.take _).trans g.1
    funext t
    exact propext ⟨Data.agree c c' (fun p q => ih _ _ p (d' _ _ q)) F G (e.symm.trans g'.1) g.1,
      Data.agree c' c (fun p q => (ih _ _ q (d' _ _ p)).symm) G F (g'.1.symm.trans e) ((m.take _).trans g'.1)⟩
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

theorem Interp.agree (good : H.Good) (h : Interp T H S ok A P) (k : Interp T H S ok B Q) (j : Join A B) : P = Q :=
  (h.join good j).unique good k

theorem Interp.candidate (good : H.Good) (h : Interp T H S ok A P) (c : ∀ k, ok k → Candidate (S k)) :
    Candidate P := by
  induction h with
  | inert => exact strongCandidate
  | univ h => exact c _ h
  | step _ _ ih => exact ih
  | hole => exact good.candidate _
  | fam => exact dataCandidate _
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

end

/-- Level `n` holds the types built from levels below `n`. No level knows the hole. -/
def Level (T : Table) (n : Nat) : Pred := fun A =>
  SN A ∧ ∃ Q, Interp T {} (fun k X => ∃ _ : k < n, Level T k X) (· < n) A Q
termination_by n

theorem below (T n) {k} (h : k < n) : (fun X => ∃ _ : k < n, Level T k X) = Level T k := by
  funext X; exact propext ⟨fun ⟨_,x⟩ => x,fun x => ⟨h,x⟩⟩

theorem levelIff {T : Table} {n A} : Level T n A ↔ SN A ∧ ∃ Q, Interp T {} (Level T) (· < n) A Q := by
  rw [Level]
  constructor
  · rintro ⟨s,Q,h⟩; exact ⟨s,Q,h.mono (fun k l => ⟨l,below T n l⟩) fun _ k => ⟨k,rfl⟩⟩
  · rintro ⟨s,Q,h⟩; exact ⟨s,Q,h.mono (fun k l => ⟨l,(below T n l).symm⟩) fun _ k => ⟨k,rfl⟩⟩

theorem levelCandidate {T : Table} (n) : Candidate (Level T n) := by
  refine ⟨fun h => (levelIff.mp h).1,?_,?_⟩
  · intro t u h r
    obtain ⟨s,Q,i⟩ := levelIff.mp h
    exact levelIff.mpr ⟨s.red r,Q,i.par noHole r.par⟩
  · intro t i h
    refine levelIff.mpr ⟨.intro _ fun u r => (levelIff.mp (h u r)).1,?_⟩
    by_cases e : ∃ u, Red t u
    · obtain ⟨u,r⟩ := e
      obtain ⟨_,Q,q⟩ := levelIff.mp (h u r)
      exact ⟨Q,.step r q⟩
    · exact ⟨SN,.inert i fun u r => e ⟨u,r⟩⟩

abbrev Means (T : Table) (H : Hole) := Interp T H (Level T) (fun _ => True)
/-- Types of fields and indices: `Type 0`, and no hole. -/
abbrev Small (T : Table) := Interp T {} (Level T) (· < 0)

theorem Means.candidate {T H} (good : Hole.Good H) {A P} (h : Means T H A P) : Candidate P :=
  Interp.candidate good h fun k _ => levelCandidate k

theorem noneValid {K : Hole} : ∀ xs, Hole.valid {} xs → K.valid xs ∧ Hole.data {} xs = K.data xs := fun _ h => h.elim

theorem Small.lift {T H A P} (h : Small T A P) : Means T H A P := h.mono (fun _ _ => ⟨trivial,rfl⟩) noneValid
theorem Small.at {T A P} (h : Small T A P) (n) : Interp T {} (Level T) (· < n) A P :=
  h.mono (fun _ e => absurd e (Nat.not_lt_zero _)) noneValid

theorem smallTame {T : Table} : Tame (Small T) :=
  ⟨fun h j => h.join noHole j,fun h k => h.unique noHole k,fun h => h.candidate noHole fun k _ => levelCandidate k⟩

theorem Level.means {T : Table} {H n A} (h : Level T n A) : SN A ∧ ∃ P, Means T H A P ∧
    ∀ m, n ≤ m → Interp T {} (Level T) (· < m) A P := by
  obtain ⟨s,P,p⟩ := levelIff.mp h
  exact ⟨s,P,p.mono (fun _ _ => ⟨trivial,rfl⟩) noneValid,
    fun m le => p.mono (fun k (l : k < n) => ⟨Nat.lt_of_lt_of_le l le,rfl⟩) noneValid⟩

/-- A family type whose fields have small readings has exactly the members read there. -/
theorem famSmall {T : Table} {key f xs} (a : T.find key = some f) (ne : key ≠ self)
    (s : Shape f.params (Small T) key f.shape xs) : Small T (.fam key xs) (Data f.params (Small T) key f.shape xs) :=
  .fam (Small T) a ne smallTame (fun _ _ h => h) s
end Param
