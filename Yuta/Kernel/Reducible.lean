import Yuta.Kernel.StrongReduction
import Yuta.Kernel.Inversion

-- Types are interpreted as sets of strongly normalizing terms, for every
-- level of the universe hierarchy at once. The interpretation is a relation
-- in Prop, so no Lean universe is spent per object universe.
namespace Yuta.Metatheory
open Yuta.Term Expr

abbrev Pred := Expr → Prop

-- Forms that never create a redex when they are eliminated.
def inert : Expr → Bool
  | .var _ | .global _ | .app .. | .split .. | .elim .. => true
  | _ => false

/-- A predicate is preserved by the chosen one-step relation. -/
abbrev StableUnder {X : Type} (step : X → X → Prop) (P : X → Prop) :=
  ∀ {t u}, step t u → P t → P u

structure Reducible {X : Type} (step : X → X → Prop) (normal neutral P : X → Prop) : Prop where
  strong : ∀ {t}, P t → normal t
  closed : StableUnder step P
  expand : ∀ {t}, neutral t → (∀ u, step t u → P u) → P t

abbrev Candidate := Reducible Red SN (fun t => inert t = true)

/-- A stable observation can restrict a candidate. Expansion then needs
the observation at the neutral term as well. -/
theorem Reducible.restrict {X : Type} {step : X → X → Prop} {N E P Q : X → Prop}
    (c : Reducible step N E P) (q : StableUnder step Q) :
    Reducible step N (fun t => E t ∧ Q t) (fun t => P t ∧ Q t) :=
  ⟨fun m => c.strong m.1,fun r m => ⟨c.closed r m.1,q r m.2⟩,
    fun e h => ⟨c.expand e.1 fun u r => (h u r).1,e.2⟩⟩

theorem Candidate.many {P} (c : Candidate P) {t u} (h : P t) (r : Reds t u) : P u := by
  induction r with
  | refl => exact h
  | cons a _ ih => exact ih (c.closed a h)

theorem Candidate.var {P} (c : Candidate P) (i) : P (.var i) := c.expand rfl (fun _ r => nomatch r)

theorem strongCandidate : Candidate SN := ⟨id,fun r h => h.red r,fun _ h => .intro _ h⟩

def ArrowOf {X : Type} (app : X → X → X) (P : X → Prop) (R : X → (X → Prop) → Prop) :=
  fun f => ∀ x, P x → ∀ Q, R x Q → Q (app f x)

abbrev Arrow := ArrowOf Expr.app

theorem ArrowOf.closed {X : Type} {app : X → X → X} {P : X → Prop} {R : X → (X → Prop) → Prop}
    {step : X → X → Prop} (left : ∀ {f g}, step f g → ∀ x, step (app f x) (app g x))
    (body : ∀ x Q, R x Q → StableUnder step Q) : StableUnder step (ArrowOf app P R) :=
  fun r h x m Q q => body x Q q (left r x) (h x m Q q)

/-- A neutral application can step only in its function or its argument.
Accessibility is needed for the latter, not for the function. -/
theorem ArrowOf.expand {X : Type} {step : X → X → Prop} {N E P : X → Prop}
    {R : X → (X → Prop) → Prop} {app : X → X → X}
    (head : ∀ {f}, E f → ∀ x, E (app f x))
    (split : ∀ {f x u}, E f → step (app f x) u →
      (∃ g, step f g ∧ u = app g x) ∨ (∃ y, step x y ∧ u = app f y))
    (acc : ∀ x, P x → Acc (fun y x => step x y) x)
    (cp : StableUnder step P) (total : ∀ x, P x → ∃ Q, R x Q)
    (cq : ∀ x Q, R x Q → Reducible step N E Q)
    (stable : ∀ {x y Q Q'}, step x y → R x Q → R y Q' → Q = Q')
    {f} (i : E f) (m : ∀ g, step f g → ArrowOf app P R g) : ArrowOf app P R f := by
  intro x hx
  induction acc x hx with
  | intro x _ ih =>
    intro Q rq
    refine (cq _ _ rq).expand (head i x) fun u r => ?_
    rcases split i r with ⟨g,w,rfl⟩ | ⟨y,w,rfl⟩
    · exact m g w x hx Q rq
    · have hy := cp w hx
      obtain ⟨Q',ry⟩ := total y hy
      cases stable w rq ry
      exact ih y w hy _ ry

/-- The dependency is common to all observations of a pair. -/
def BothOf {X : Type} (observe : (X → X → Prop) → X → Prop)
    (P : X → Prop) (R : X → (X → Prop) → Prop) :=
  observe fun x y => P x ∧ ∀ Q, R x Q → Q y

/-- Strong pairs must pass the field test at every reachable packing. -/
def Packed {X : Type} (normal : X → Prop) (reach join : X → X → Prop)
    (pack : X → X → X → X) (T : X) (fields : X → X → Prop) (t : X) :=
  normal t ∧ ∀ s x y, reach t (pack s x y) → join s T ∧ fields x y

theorem Packed.candidate {X : Type} {step reach join : X → X → Prop} {N E : X → Prop}
    {pack : X → X → X → X} {T fields}
    (normal : Reducible step N E N)
    (prepend : ∀ {t u v}, step t u → reach u v → reach t v)
    (first : ∀ {t s x y}, E t → reach t (pack s x y) →
      ∃ u, step t u ∧ reach u (pack s x y)) :
    Reducible step N E (Packed N reach join pack T fields) := by
  refine ⟨fun h => h.1,fun r h => ⟨normal.closed r h.1,fun s x y w => h.2 s x y (prepend r w)⟩,?_⟩
  intro t n h
  refine ⟨normal.expand n fun u r => (h u r).1,fun s x y w => ?_⟩
  obtain ⟨u,r,q⟩ := first n w
  exact (h u r).2 s x y q

abbrev observePair := Packed SN Reds Join Expr.pack
abbrev Both (T : Expr) := BothOf (observePair T)

section
variable {P : Pred} {R R' : Expr → Pred → Prop}

/-- Only the fibers over members of the domain affect Π and Σ. -/
theorem fiberEq {X Y : Type} {P : X → Prop} {R R' : X → Y → Prop} (t : ∀ x, P x → ∃ Q, R x Q) (t' : ∀ x, P x → ∃ Q, R' x Q)
    (agree : ∀ x Q, R x Q → ∀ Q', R' x Q' → Q = Q') (x : X) (hx : P x) :
    R x = R' x := by
  funext Q
  apply propext
  constructor
  · intro r
    obtain ⟨Q',r'⟩ := t' x hx
    exact (agree x Q r Q' r').symm ▸ r'
  · intro r'
    obtain ⟨Q',r⟩ := t x hx
    exact (agree x Q' r Q r') ▸ r

theorem ArrowOf.congr {X : Type} {app : X → X → X} {P : X → Prop} {R R' : X → (X → Prop) → Prop}
    (eq : ∀ x, P x → R x = R' x) : ArrowOf app P R = ArrowOf app P R' := by
  funext f
  apply propext
  exact forall_congr' fun x => forall_congr' fun hx => by rw [eq x hx]

theorem BothOf.congr {X : Type} {observe : (X → X → Prop) → X → Prop}
    {P : X → Prop} {R R' : X → (X → Prop) → Prop}
    (eq : ∀ x, P x → R x = R' x) : BothOf observe P R = BothOf observe P R' := by
  apply congrArg observe
  funext x y
  exact propext (and_congr_right fun hx => by rw [eq x hx])

/-- A family is tested at every reachable constructor. Parameters and
recursive fields enter only through the test on the constructor arguments. -/
theorem Candidate.data {key : String} {test : Nat → List Expr → Prop}
    (spec : ∀ {t}, P t ↔ SN t ∧ ∀ j ys, Reds t (.intro key j ys) → test j ys) : Candidate P := by
  refine ⟨fun h => (spec.mp h).1,?_,?_⟩
  · intro t u r h
    obtain ⟨s,w⟩ := spec.mp h
    exact spec.mpr ⟨s.red r,fun j ys p => w j ys (.cons r p)⟩
  · intro t i h
    refine spec.mpr ⟨.intro _ fun u r => (spec.mp (h u r)).1,fun j ys r => ?_⟩
    cases r with
    | refl => contradiction
    | cons r w => exact (spec.mp (h _ r)).2 j ys w

theorem Reds.inertPack {t s x y} (n : inert t = true) (r : Reds t (.pack s x y)) :
    ∃ u, Red t u ∧ Reds u (.pack s x y) := by
  cases r with
  | refl => contradiction
  | cons r w => exact ⟨_,r,w⟩

theorem Red.inertApp {f x u} (i : inert f = true) (r : Red (.app f x) u) :
    (∃ g, Red f g ∧ u = .app g x) ∨ (∃ y, Red x y ∧ u = .app f y) := by
  cases r with
  | beta => contradiction
  | appL r => exact .inl ⟨_,r,rfl⟩
  | appR r => exact .inr ⟨_,r,rfl⟩

theorem Both.candidate {T : Expr} : Candidate (Both T P R) := by
  refine Packed.candidate (pack := Expr.pack) (reach := Reds) (join := Join)
    (T := T) (fields := fun x y => P x ∧ ∀ Q, R x Q → Q y) strongCandidate StepsOf.cons Reds.inertPack

theorem Arrow.candidate (cp : Candidate P) (t : ∀ x, P x → ∃ Q, R x Q)
    (cq : ∀ x Q, R x Q → Candidate Q)
    (stable : ∀ {x y Q Q'}, Red x y → R x Q → R y Q' → Q = Q') :
    Candidate (Arrow P R) := by
  refine ⟨?_,?_,?_⟩
  · intro f m
    obtain ⟨Q,r⟩ := t _ (cp.var 0)
    exact ((cq _ _ r).strong (m _ (cp.var 0) _ r)).reflect (.app · (.var 0)) .appL
  · exact ArrowOf.closed (app := Expr.app) (fun r _ => .appL r) fun x Q q => (cq x Q q).closed
  · exact ArrowOf.expand (app := Expr.app) (fun _ _ => rfl) Red.inertApp
      (fun _ => cp.strong) cp.closed t cq stable

/-- An interpreted universe is a candidate when readings persist along reduction
and extend backwards, including irreducible neutral terms. -/
theorem Candidate.universe {L : Pred} {I : Expr → Pred → Prop}
    (spec : ∀ {A}, L A ↔ SN A ∧ ∃ Q, I A Q)
    (forward : ∀ {A B Q}, I A Q → Red A B → I B Q)
    (back : ∀ {A B Q}, Red A B → I B Q → I A Q)
    (neutral : ∀ {A}, inert A = true → (∀ B, ¬ Red A B) → I A SN) : Candidate L := by
  refine ⟨fun h => (spec.mp h).1,?_,?_⟩
  · intro t u r h
    obtain ⟨s,Q,i⟩ := spec.mp h
    exact spec.mpr ⟨s.red r,Q,forward i r⟩
  · intro t i h
    refine spec.mpr ⟨.intro _ fun u r => (spec.mp (h u r)).1,?_⟩
    by_cases e : ∃ u, Red t u
    · obtain ⟨u,r⟩ := e
      obtain ⟨_,Q,q⟩ := spec.mp (h u r)
      exact ⟨Q,back r q⟩
    · exact ⟨SN,neutral i fun u r => e ⟨u,r⟩⟩

end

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

/-- Operations on one term or on a tuple of terms. The two models differ
in conversion, in the interpretation of pairs and in their base cases. -/
structure TypeForms (X : Type) where
  univ : Nat → X
  pi : YutaUsage.Calls → YutaUsage.Grant → X → X → X
  sigma : YutaUsage.Grant → YutaUsage.Grant → X → X → X
  fam : String → List X → X
  inst : X → X → X
  app : X → X → X
  observe : X → (X → X → Prop) → X → Prop
  step : X → X → Prop

abbrev TypeForms.arrow {X} (L : TypeForms X) := ArrowOf L.app
abbrev TypeForms.both {X} (L : TypeForms X) (T : X) := BothOf (L.observe T)

abbrev ReadingOf (X : Type) := X → (X → Prop) → Prop
abbrev FamiliesOf (X : Type) := ReadingOf X → String → List X → (X → Prop) → Prop

inductive ReadsType {X : Type} (L : TypeForms X) (G : ReadingOf X) (F : FamiliesOf X)
    (S : Nat → X → Prop) (ok : Nat → Prop) : ReadingOf X where
  | given : G A P → ReadsType L G F S ok A P
  | univ : ok k → ReadsType L G F S ok (L.univ k) (S k)
  | pi (R : ReadingOf X) : ReadsType L G F S ok a P → (∀ x, P x → ∃ Q, R x Q) →
      (∀ x Q, R x Q → ReadsType L G F S ok (L.inst x e) Q) →
      ReadsType L G F S ok (L.pi k b a e) (L.arrow P R)
  | sigma (R : ReadingOf X) : ReadsType L G F S ok a P → (∀ x, P x → ∃ Q, R x Q) →
      (∀ x Q, R x Q → ReadsType L G F S ok (L.inst x e) Q) →
      ReadsType L G F S ok (L.sigma b c a e) (L.both (L.sigma b c a e) P R)
  | read (I : ReadingOf X) : F I key xs P → (∀ A Q, I A Q → ReadsType L G F S ok A Q) →
      ReadsType L G F S ok (L.fam key xs) P
  | step : L.step A B → ReadsType L G F S ok B P → ReadsType L G F S ok A P

namespace ReadsType
variable {X : Type} {L : TypeForms X} {G H : ReadingOf X} {F K : FamiliesOf X}
  {S S' : Nat → X → Prop} {ok ok' : Nat → Prop} {A : X} {P : X → Prop}

theorem mapFamilies (h : ReadsType L G F S ok A P) (w : ∀ k, ok k → ok' k ∧ S k = S' k)
    (base : ∀ A P, G A P → H A P) (z : ∀ {I k xs Q}, F I k xs Q →
      (∀ A P, I A P → ReadsType L G F S ok A P) →
      (∀ A P, I A P → ReadsType L H K S' ok' A P) → ReadsType L H K S' ok' (L.fam k xs) Q) :
    ReadsType L H K S' ok' A P := by
  induction h with
  | given a => exact .given (base _ _ a)
  | univ h => rw [(w _ h).2]; exact .univ (w _ h).1
  | pi R _ t _ i j => exact .pi R i t j
  | sigma R _ t _ i j => exact .sigma R i t j
  | read I f d ih => exact z f d ih
  | step r _ ih => exact .step r ih

theorem map (h : ReadsType L G F S ok A P) (w : ∀ k, ok k → ok' k ∧ S k = S' k)
    (base : ∀ A P, G A P → H A P) (z : ∀ {I k xs Q}, F I k xs Q → K I k xs Q) :
    ReadsType L H K S' ok' A P :=
  h.mapFamilies w base fun f _ ih => .read _ (z f) ih

/-- The scalar universe also requires strong normalization. For tuples
normalization is already known and existence of a reading suffices. -/
def level (L : TypeForms X) (G : ReadingOf X) (F : FamiliesOf X)
    (guard : X → Prop → Prop) (n : Nat) : X → Prop := fun A =>
  guard A (∃ Q, ReadsType L G F (fun k t => ∃ _ : k < n, level L G F guard k t) (· < n) A Q)
termination_by n

theorem levelIff {guard : X → Prop → Prop} {n : Nat} :
    level L G F guard n A ↔ guard A (∃ Q, ReadsType L G F (level L G F guard) (· < n) A Q) := by
  let U := level L G F guard
  have e : ∀ k, k < n → (fun t => ∃ _ : k < n, U k t) = U k :=
    fun k h => funext fun _ => propext ⟨fun ⟨_,x⟩ => x,fun x => ⟨h,x⟩⟩
  rw [level]
  apply Iff.of_eq
  apply congrArg (guard A)
  apply propext
  exact exists_congr fun _ =>
    ⟨fun h => h.map (fun k l => ⟨l,e k l⟩) (fun _ _ a => a) (fun f => f),
     fun h => h.map (fun k l => ⟨l,(e k l).symm⟩) (fun _ _ a => a) (fun f => f)⟩

local notation "Reads" => ReadsType L G F S ok

/-- Inverting either dependent binder recovers its domain and its fibers. -/
abbrev Binder (I : ReadingOf X) (inst : X → X → X) (a e : X)
    (form : (X → Prop) → ReadingOf X → X → Prop) (Q : X → Prop) : Prop :=
  ∃ P R, I a P ∧ (∀ x, P x → ∃ U, R x U) ∧
    (∀ x U, R x U → I (inst x e) U) ∧ Q = form P R

/-- Follow conversions from a requested binder to the head of a reading.
The domain, instantiated fibers and result must agree at that head. -/
theorem binder {a e form} (h : Reads A P) (J : X → Prop) (j : J A)
    (step : ∀ {B C}, J B → L.step B C → J C)
    (base : ∀ {B Q}, G B Q → ¬ J B)
    (uni : ∀ k, J (L.univ k) → False) (fam : ∀ k xs, J (L.fam k xs) → False)
    (pi : ∀ {k b u v Q}, Binder Reads L.inst u v L.arrow Q →
      J (L.pi k b u v) → Binder Reads L.inst a e form Q)
    (sigma : ∀ {b c u v Q}, Binder Reads L.inst u v (L.both (L.sigma b c u v)) Q →
      J (L.sigma b c u v) → Binder Reads L.inst a e form Q) :
    Binder Reads L.inst a e form P := by
  induction h with
  | given g => exact absurd j (base g)
  | univ => exact absurd j (uni _)
  | read => exact absurd j (fam _ _)
  | pi R p t q => exact pi ⟨_,R,p,t,q,rfl⟩ j
  | sigma R p t q => exact sigma ⟨_,R,p,t,q,rfl⟩ j
  | step r _ ih => exact ih (step j r)

theorem Binder.transport {a e a' e' form form'} (h : Binder Reads L.inst a e form P)
    (dom : ∀ {Q}, Reads a Q → Reads a' Q)
    (body : ∀ x {Q}, Reads (L.inst x e) Q → Reads (L.inst x e') Q)
    (eq : ∀ D R, form D R = form' D R) : Binder Reads L.inst a' e' form' P := by
  obtain ⟨D,R,p,t,q,u⟩ := h
  exact ⟨D,R,dom p,t,fun x Q m => body x (q x Q m),u.trans (eq D R)⟩

theorem unique
    (forward : ∀ {A B P}, L.step A B → Reads A P → Reads B P)
    (base : ∀ {A P Q}, G A P → Reads A Q → P = Q)
    (uni : ∀ {k Q}, Reads (L.univ k) Q → Q = S k)
    (pi : ∀ {k b a e Q}, Reads (L.pi k b a e) Q → Binder Reads L.inst a e L.arrow Q)
    (sigma : ∀ {b c a e Q}, Reads (L.sigma b c a e) Q →
      Binder Reads L.inst a e (L.both (L.sigma b c a e)) Q)
    (single : ∀ {I k xs P Q}, F I k xs P → (∀ A U, I A U → ∀ V, Reads A V → U = V) →
      Reads (L.fam k xs) Q → P = Q)
    {Q} (h : Reads A P) (k : Reads A Q) : P = Q := by
  induction h generalizing Q with
  | given g => exact base g k
  | univ => exact (uni k).symm
  | read _ f _ ih => exact single f ih k
  | step r _ ih => exact ih (forward r k)
  | pi R _ t _ i j =>
    obtain ⟨_,_,p',t',q',rfl⟩ := pi k
    cases i p'
    exact ArrowOf.congr (app := L.app) (fiberEq t t' fun x Q r Q' r' => j x Q r (q' x Q' r'))
  | sigma R _ t _ i j =>
    obtain ⟨_,_,p',t',q',rfl⟩ := sigma k
    cases i p'
    exact BothOf.congr (observe := L.observe _) (fiberEq t t' fun x Q r Q' r' => j x Q r (q' x Q' r'))

/-- Closure depends on the interpreted predicate, not on the source type.
Only the arrow case needs closure of the domain and fibers. -/
theorem closedUnder (C : (X → Prop) → Prop)
    (base : ∀ {A P}, G A P → C P) (low : ∀ k, ok k → C (S k))
    (families : ∀ {I k xs P}, F I k xs P → C P)
    (pair : ∀ {T P R}, C (L.both T P R))
    (arrow : ∀ {P : X → Prop} {R : ReadingOf X} {e}, C P → (∀ x, P x → ∃ Q, R x Q) →
      (∀ x Q, R x Q → Reads (L.inst x e) Q) → (∀ x Q, R x Q → C Q) → C (L.arrow P R))
    (h : Reads A P) : C P := by
  induction h with
  | given g => exact base g
  | univ h => exact low _ h
  | step _ _ ih => exact ih
  | read _ f => exact families f
  | sigma => exact pair
  | pi R _ t q cp cq => exact arrow cp t q cq

end ReadsType

abbrev FamilyRule := FamiliesOf Expr

inductive NeutralType : ReadingOf Expr where
  | inert : inert A = true → (∀ B, ¬ Red A B) → NeutralType A SN

abbrev scalarForms : TypeForms Expr :=
  ⟨.univ,.pi,.sigma,.fam,fun x => Yuta.Term.subst [x],.app,observePair,Red⟩

abbrev Interpretation := ReadsType scalarForms NeutralType

section
variable {F G : FamilyRule} {S S' : Nat → Pred} {ok ok' : Nat → Prop} {A B a e : Expr} {P Q : Pred}

theorem Interpretation.map (h : Interpretation F S ok A P) (w : ∀ k, ok k → ok' k ∧ S k = S' k)
    (z : ∀ {I k xs Q}, F I k xs Q → G I k xs Q) : Interpretation G S' ok' A P := by
  exact ReadsType.map h w (fun _ _ h => h) z

theorem Interpretation.back (r : Reds A B) (h : Interpretation F S ok B P) : Interpretation F S ok A P := by
  induction r with
  | refl => exact h
  | cons a _ ih => exact .step a (ih h)

theorem Both.agree {T T' : Expr} (h : Join T T') (P : Pred) (R : Expr → Pred → Prop) :
    Both T P R = Both T' P R := by
  have : ∀ {T T'}, Join T T' → ∀ t, Both T P R t → Both T' P R t := fun j t h =>
    ⟨h.1,fun s x y r => ⟨(h.2 s x y r).1.trans j,(h.2 s x y r).2⟩⟩
  funext t; exact propext ⟨this h t,this h.symm t⟩

def FamilyRule.Stable (F : FamilyRule) : Prop :=
  ∀ {I k xs ys P}, F I k xs P → Pars xs ys → F I k ys P

theorem Interpretation.parallel (good : F.Stable) (h : Interpretation F S ok A P) (r : Par A B) : Interpretation F S ok B P := by
  induction h generalizing B with
  | given g =>
    obtain ⟨a,b⟩ := g
    cases r.reds with
    | refl => exact .given (.inert a b)
    | cons x _ => exact absurd x (b _)
  | univ h => cases r; exact .univ h
  | pi R _ t _ i j =>
    cases r with
    | pi l r => exact .pi R (i l) t (fun x Q m => j x Q m (r.inst (.same [x])))
  | sigma R _ t _ i j =>
    change Interpretation F S ok B (Both _ _ R)
    rw [Both.agree r.join]
    cases r with
    | sigma l r => exact .sigma R (i l) t (fun x Q m => j x Q m (r.inst (.same [x])))
  | read I f sub _ => cases r with | fam r => exact .read I (good f r) sub
  | step s _ ih =>
    obtain ⟨_,l,k⟩ := diamond s.par r
    exact .back k.reds (ih l)

theorem Interpretation.steps (good : F.Stable) (h : Interpretation F S ok A P) (r : Star A B) : Interpretation F S ok B P := by
  induction r with
  | refl => exact h
  | cons a _ ih => exact ih (h.parallel good a)

-- Conversion through a common reduct, with no typing premise on B.
theorem Interpretation.convert (good : F.Stable) (h : Interpretation F S ok A P) (r : Join A B) : Interpretation F S ok B P := by
  obtain ⟨_,l,k⟩ := r
  exact .back k.reds (h.steps good l)

theorem Interpretation.ofInert (h : Interpretation F S ok A P) (i : Yuta.Metatheory.inert A = true) (n : ∀ B, ¬ Red A B) :
    P = SN := by
  cases h with
  | given g => cases g; rfl
  | univ | pi | sigma | read => simp [Yuta.Metatheory.inert] at i
  | step r => exact absurd r (n _)

theorem Interpretation.ofUniv {k} (h : Interpretation F S ok (.univ k) P) : P = S k ∧ ok k := by
  cases h with
  | given g => cases g with | inert i => simp [Yuta.Metatheory.inert] at i
  | univ h => exact ⟨rfl,h⟩
  | step r => cases r

theorem Interpretation.ofPi {k b} (h : Interpretation F S ok (.pi k b a e) P) : ∃ P' R, Interpretation F S ok a P' ∧
    (∀ x, P' x → ∃ Q, R x Q) ∧ (∀ x Q, R x Q → Interpretation F S ok (Yuta.Term.subst [x] e) Q) ∧
    P = Arrow P' R := by
  refine ReadsType.binder (a := a) (e := e) (form := Arrow) h (Star (.pi k b a e)) .refl
    (fun j r => j.trans (.cons r.par .refl)) ?base ?_ ?_ ?pi ?sigma
  case base => rintro _ _ ⟨i,_⟩ j; obtain ⟨_,_,rfl,_,_⟩ := j.pi; contradiction
  case pi =>
    intro _ _ _ _ _ v j
    obtain ⟨_,_,eq,l,r⟩ := j.pi
    cases eq
    exact ReadsType.Binder.transport v (Interpretation.back l.reds)
      (fun x => Interpretation.back (r.map (Yuta.Term.subst [x]) (fun p => p.inst (.same [x]))).reds)
      (fun _ _ => rfl)
  all_goals intros; rename_i j; obtain ⟨_,_,eq,_,_⟩ := j.pi; cases eq

theorem Interpretation.ofSigma {b c} (h : Interpretation F S ok (.sigma b c a e) P) : ∃ P' R, Interpretation F S ok a P' ∧
    (∀ x, P' x → ∃ Q, R x Q) ∧ (∀ x Q, R x Q → Interpretation F S ok (Yuta.Term.subst [x] e) Q) ∧
    P = Both (.sigma b c a e) P' R := by
  refine ReadsType.binder (a := a) (e := e) (form := Both (.sigma b c a e)) h (Star (.sigma b c a e)) .refl
    (fun j r => j.trans (.cons r.par .refl)) ?base ?_ ?_ ?pi ?sigma
  case base => rintro _ _ ⟨i,_⟩ j; obtain ⟨_,_,rfl,_,_⟩ := j.sigma; contradiction
  case sigma =>
    intro _ _ _ _ _ v j
    obtain ⟨_,_,eq,l,r⟩ := j.sigma
    cases eq
    exact ReadsType.Binder.transport v (Interpretation.back l.reds)
      (fun x => Interpretation.back (r.map (Yuta.Term.subst [x]) (fun p => p.inst (.same [x]))).reds)
      (Both.agree j.join.symm)
  all_goals intros; rename_i j; obtain ⟨_,_,eq,_,_⟩ := j.sigma; cases eq

theorem Interpretation.deterministic (good : F.Stable)
    (single : ∀ {I k xs P Q}, F I k xs P →
      (∀ A U, I A U → ∀ V, Interpretation F S ok A V → U = V) →
      Interpretation F S ok (.fam k xs) Q → P = Q)
    (h : Interpretation F S ok A P) (k : Interpretation F S ok A Q) : P = Q := by
  refine ReadsType.unique (L := scalarForms) (F := F) (G := NeutralType) (S := S) (ok := ok)
    (fun r m => Interpretation.parallel good m r.par) ?_
    (fun m => (Interpretation.ofUniv m).1) Interpretation.ofPi Interpretation.ofSigma
    single h k
  intro _ _ _ g m
  cases g with | inert i n => exact (Interpretation.ofInert m i n).symm

theorem argument (t : Expr) {x y} (r : Red x y) : Par (Yuta.Term.subst [x] t) (Yuta.Term.subst [y] t) :=
  (Par.same t).inst (.cons r.par .nil)

theorem Interpretation.reducible
    (families : ∀ {I k xs P}, F I k xs P → Candidate P)
    (coherent : ∀ {A B P Q}, Interpretation F S ok A P → Par A B → Interpretation F S ok B Q → P = Q)
    (h : Interpretation F S ok A P) (c : ∀ k, ok k → Candidate (S k)) : Candidate P := by
  refine ReadsType.closedUnder Candidate ?_ c families Both.candidate ?_ h
  · intro _ _ g; cases g; exact strongCandidate
  · intro _ _ _ cp t q cq
    exact Arrow.candidate cp t cq fun r rx ry =>
      coherent (q _ _ rx) (argument _ r) (q _ _ ry)

end

inductive Model.Rule (M : Model) (kn : String → Prop) : FamilyRule where
  | known : kn key → M.index key xs → Rule M kn (fun _ _ => False) key xs (M.data key xs)

abbrev Interp (M : Model) (S : Nat → Pred) (ok : Nat → Prop) (kn : String → Prop) :=
  Interpretation (M.Rule kn) S ok

section
variable {M N : Model} {S S' : Nat → Pred} {ok ok' : Nat → Prop} {kn kn' : String → Prop} {A B a e : Expr} {P Q : Pred}

theorem Interp.fam {key xs} (h : kn key) (i : M.index key xs) :
    Interp M S ok kn (.fam key xs) (M.data key xs) :=
  .read _ (.known h i) fun _ _ e => e.elim

theorem Model.Good.stableRule (good : M.Good) : (M.Rule kn).Stable := by
  intro I k xs ys P f r
  cases f with
  | known h i => rw [good.stable (Par.fam r).join]; exact .known h (good.index i r)

theorem Interp.mono (h : Interp M S ok kn A P) (w : ∀ k, ok k → ok' k ∧ S k = S' k)
    (z : ∀ k, kn k → kn' k ∧ M.data k = N.data k ∧ M.index k = N.index k) :
    Interp N S' ok' kn' A P := by
  apply h.map w
  intro I k xs Q f
  cases f with
  | known h i => obtain ⟨a,b,c⟩ := z _ h; rw [b]; exact .known a (c ▸ i)

theorem Interp.par (good : M.Good) (h : Interp M S ok kn A P) (r : Par A B) : Interp M S ok kn B P :=
  h.parallel good.stableRule r

theorem Interp.star (good : M.Good) (h : Interp M S ok kn A P) (r : Star A B) : Interp M S ok kn B P :=
  h.steps good.stableRule r

theorem Interp.join (good : M.Good) (h : Interp M S ok kn A P) (r : Join A B) : Interp M S ok kn B P :=
  h.convert good.stableRule r

theorem Interp.ofFam (good : M.Good) {key xs} (h : Interp M S ok kn (.fam key xs) P) :
    P = M.data key xs ∧ kn key ∧ ∃ ys, Star (.fam key xs) (.fam key ys) ∧ M.index key ys := by
  generalize eq : Expr.fam key xs = A at h
  induction h generalizing xs with
  | given g => cases g with | inert i => subst eq; simp [Yuta.Metatheory.inert] at i
  | univ | pi | sigma => cases eq
  | read _ f => cases f with | known h i => cases eq; exact ⟨rfl,h,_,.refl,i⟩
  | step r _ ih =>
    subst eq
    have j := r.par
    cases r with
    | fam r =>
      obtain ⟨p,k,ys,s,i⟩ := ih rfl
      exact ⟨p.trans (good.stable j.join.symm),k,ys,.cons j s,i⟩

theorem Interp.unique (good : M.Good) (h : Interp M S ok kn A P) (k : Interp M S ok kn A Q) : P = Q := by
  refine Interpretation.deterministic (F := M.Rule kn) good.stableRule ?_ h k
  intro I key xs P Q f _ other
  cases f with | known => exact (Interp.ofFam good other).1.symm

theorem Interp.agree (good : M.Good) (h : Interp M S ok kn A P) (k : Interp M S ok kn B Q) (j : Join A B) : P = Q :=
  (h.join good j).unique good k

theorem Interp.candidate (good : M.Good) (h : Interp M S ok kn A P) (c : ∀ k, ok k → Candidate (S k)) :
    Candidate P := by
  refine h.reducible ?_ (fun x r y => Interp.unique good (Interp.par good x r) y) c
  intro I key xs P f
  cases f with | known => exact good.candidate _ _

theorem Candidate.beta (c : Candidate Q) {k b x} (ha : SN a) (he : SN e) (hx : SN x)
    (m : Q (Yuta.Term.subst [x] e)) : Q (.app (.lam k b a e) x) := by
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
namespace FamilyRule

abbrev level (F : FamilyRule) :=
  ReadsType.level scalarForms NeutralType F (fun A p => SN A ∧ p)

theorem levelIff {F : FamilyRule} {n A} :
    level F n A ↔ SN A ∧ ∃ Q, Interpretation F (level F) (· < n) A Q :=
  ReadsType.levelIff (guard := fun A p => SN A ∧ p)

theorem levelCandidate {F : FamilyRule} (good : F.Stable) (n) : Candidate (level F n) :=
  Candidate.universe levelIff (fun i r => i.parallel good r.par)
    (fun r q => .step r q) (fun i n => .given (.inert i n))

end FamilyRule

abbrev Level (M : Model) := FamilyRule.level (M.Rule M.known)

theorem levelIff {M : Model} {n T} :
    Level M n T ↔ SN T ∧ ∃ Q, Interp M (Level M) (· < n) M.known T Q :=
  FamilyRule.levelIff

theorem levelCandidate {M : Model} (good : M.Good) (n) : Candidate (Level M n) :=
  FamilyRule.levelCandidate (F := M.Rule M.known) good.stableRule n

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
end Yuta.Metatheory
