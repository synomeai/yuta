import research.K9
import research.K76Link

namespace Research.Transform
open K76 K81 OpenBoundary

-- One public observation type along a chain. Extra internal facts are private.
structure Spec (O : Type) where
  I : Type
  api : Interface I
  state : I → Type
  rule : Rule api state
  mono : ∀ i (c : api.Cmd i) s P Q,
    (∀ r t, P r t → Q r t) → rule c s P → rule c s Q
  start : I
  initial : state start
  see : ∀ i, state i → O

variable {O : Type} {A B C D : Spec O}

structure Plan (A B : Spec O) where
  index : A.I → B.I
  code : Impl A.api B.api index

-- Package the relation as data: erasing proof terms alone is insufficient
-- if a target attempts to keep the relation or the source tree.
structure Cert (f : Plan A B) where
  rel : RelAt f.index A.state B.state
  start : f.index A.start = B.start
  init : rel _ A.initial (start.symm ▸ B.initial)
  visible : ∀ i s t, rel i s t → A.see i s = B.see _ t
  valid : Implements rel A.rule B.rule f.code

abbrev Verified (A B : Spec O) := Σ f : Plan A B, Cert f

abbrev seq (f : Plan A B) (g : Plan B C) : Plan A C :=
  ⟨g.index ∘ f.index,chain f.code g.code⟩

theorem entry {I J : Type} {s : I → Type} {t : J → Type} {f : I → J}
    {R : RelAt f s t} {i j : I} {k : J} {x : s j} {y : t k}
    (a : i = j) (b : f j = k) (h : R j x (b.symm ▸ y)) :
    R i (a.symm ▸ x) ((congrArg f a |>.trans b).symm ▸ y) := by
  cases a; exact h

def compose {f : Plan A B} {g : Plan B C} (p : Cert f) (q : Cert g) : Cert (seq f g) where
  rel := K81.through (ρ := f.index) (τ := g.index) p.rel q.rel
  start := (congrArg g.index p.start).trans q.start
  init := ⟨_,p.init,entry p.start q.start q.init⟩
  visible := by
    rintro i s t ⟨u,a,b⟩
    exact (p.visible i s u a).trans (q.visible _ u t b)
  valid := K81.compose p.valid q.valid

abbrev unit (A : Spec O) : Plan A A :=
  ⟨id,fun {_} c => .ask c fun r => .ret (.back _ (.done r))⟩

def identity (A : Spec O) : Cert (unit A) where
  rel := fun _ s t => s = t
  start := rfl
  init := rfl
  visible := by rintro _ _ _ rfl; rfl
  valid := by
    rintro i c s t eq P Q post pre
    change s = t at eq
    subst t
    exact A.mono i c s P (fun r u => Q _ (.back _ (.done r)) u)
      (fun r u h => post r u u rfl h) pre

-- An empty simulation discharges every operation implication.
theorem vacuous (f : Plan A B) :
    Implements (fun _ _ _ => False) A.rule B.rule f.code := by
  intro _ _ _ _ h; contradiction

theorem populated {f : Plan A B} (p : Cert f) :
    ∃ i s t, p.rel i s t := ⟨_,_,_,p.init⟩
end Research.Transform

namespace Research.Transform
open K76 K81 OpenBoundary
variable {O : Type} {A B C D : Spec O}

theorem left (f : Plan A B) {i} (c : A.api.Cmd i) :
    (seq (unit A) f).code c = f.code c := by
  change K76.bind (K76.bind (f.code c) _) _ = _
  erw [bindAssoc]
  suffices ∀ {j} (x : Comp B.api (Out f.index (Answer A.api c)) j),
      K76.bind x (fun _ a => .ret a) = x by
    refine Eq.trans ?_ (this (f.code c))
    apply congrArg (K76.bind (f.code c))
    funext j a
    cases a with | back i r => cases r; rfl
  intro j x
  induction x with
  | ret => rfl
  | ask e k ih => exact congrArg (Comp.ask e) (funext ih)

theorem eraseUnit (B : Spec O) {V : B.I → Type} {i} (x : Comp B.api V i)
    (k : ∀ j, Out id V j → Comp B.api V j)
    (law : ∀ j a, k j (.back j a) = .ret a) :
    K76.bind (lower (unit B).code x) k = x := by
  induction x with
  | ret v => exact law _ v
  | ask c t ih => exact congrArg (Comp.ask c) (funext ih)

theorem right (f : Plan A B) {i} (c : A.api.Cmd i) :
    (seq f (unit B)).code c = f.code c := by
  unfold seq K81.chain
  apply eraseUnit
  intro j a
  cases a; rfl

theorem assoc (f : Plan A B) (g : Plan B C) (h : Plan C D) {i} (c : A.api.Cmd i) :
    (seq (seq f g) h).code c = (seq f (seq g h)).code c := by
  change K81.chain (K81.chain f.code g.code) h.code c = K81.chain f.code (K81.chain g.code h.code) c
  unfold K81.chain
  rw [lowerBind,bindAssoc]
  erw [lowerChain,bindAssoc]
  apply congrArg (K76.bind (lower h.code (lower g.code (f.code c))))
  funext j a
  cases a with | back _ b => cases b with | back _ d => cases d; rfl
end Research.Transform

namespace Research.Transform
open K76 K81 K81.Ticket K84 OpenBoundary

-- Publicly show the protocol index, keep the physical ledger private.
abbrev publicSpec : Spec Public where
  I := Public
  api := high
  state := AState
  rule := d
  mono := by
    intro i c s P Q h ok
    cases c
    exact ⟨ok.1,fun r => h r () (ok.2 r)⟩
  start := .held 0
  initial := ()
  see i _ := i

def privateSpec (f : Shares.Part (n+1)) (l : Ledger) : Spec Public where
  I := Private
  api := low
  state := Concrete
  rule := rules f
  mono := by
    intro i c s P Q h ok
    cases c with
    | take m x => exact ⟨ok.1,ok.2.1,h () _ ok.2.2⟩
    | settle m => exact fun r => h r _ (ok r)
  start := .boundary (.held 0)
  initial := l
  see i _ := match i with | .boundary p => p | .pending m => .held m

def ticket {f : Shares.Part (n+1)} {l : Ledger}
    (start : Inv f (.boundary (.held 0)) l) : Verified publicSpec (privateSpec f l) :=
  ⟨⟨Private.boundary,translate fresh⟩,relates f,rfl,start,fun _ _ _ _ => rfl,certified f⟩

-- T4: put two full owners and an arbitrary third component in one world.
open Shares K70.Rights
theorem swapOwners (a b f : Part n) : add a (add b f) = add b (add a f) := by
  funext k j
  exact Nat.add_left_comm _ _ _

theorem separated (w : Current) (a b : Key) (f : Part (n+1))
    (h : valid w (add (full a) (add (full b) f))) :
    a.address ≠ b.address ∧
    valid (advance (advance w a) b) (add (full (next a)) (add (full (next b)) f)) ∧
    advance (advance w a) b = advance (advance w b) a := by
  have diff : a.address ≠ b.address := by
    intro e
    have x := (h a 0).2 (by simp [add,full]; omega)
    have y := (h b 0).2 (by simp [add,full]; split <;> omega)
    rw [e,y] at x
    subst b
    have z := (h a 0).1
    simp [add,full] at z; omega
  refine ⟨diff,?_,?_⟩
  · have one := recover _ _ _ h
    rw [swapOwners] at one
    rw [swapOwners]
    exact recover _ _ _ one
  · funext i
    by_cases e : i = a.address
    · simp [advance,e,diff]
    · simp [advance,e]

-- T5: a general specification may ask for data-valued evidence.
structure Contract where
  carrier : Type
  evidence : carrier → Type
abbrev Realization (s : Contract) := Σ x, s.evidence x
def interaction (A B : Spec O) : Contract := ⟨Plan A B,Cert⟩
def pure (A : Type) (p : A → Prop) : Contract := ⟨A, fun x => PLift (p x)⟩
theorem math (p : Prop) : Nonempty (Realization (pure Unit (fun _ => p))) ↔ p :=
  ⟨fun ⟨x⟩ => x.2.down,fun h => ⟨⟨(),⟨h⟩⟩⟩⟩
theorem asOperation (A B : Spec O) : Realization (interaction A B) = Verified A B := rfl

-- T6: checked transports of artifacts. Some change programs, others only
-- change the certificate. Equality concerns the destination guarantee.
structure Pass (s t : Contract) where
  code : s.carrier → t.carrier
  proof : ∀ x, s.evidence x → t.evidence (code x)
def Pass.apply (p : Pass s t) (x : Realization s) : Realization t :=
  ⟨p.code x.1,p.proof _ x.2⟩
def Pass.after (q : Pass t u) (p : Pass s t) : Pass s u :=
  ⟨q.code ∘ p.code,fun x h => q.proof _ (p.proof x h)⟩
theorem fuse (q : Pass t u) (p : Pass s t) (x : Realization s) :
    (q.after p).apply x = q.apply (p.apply x) := rfl

def downstream {A B C : Spec O} (g : Verified B C) :
    Pass (interaction A B) (interaction A C) :=
  ⟨fun f => seq f g.1,fun _ h => compose h g.2⟩
def swap (x : Realization s) : Pass s s := ⟨fun _ => x.1,fun _ _ => x.2⟩
def fromLink {P : A → Prop} {Q : B → Prop} (p : Link.Pass P Q) :
    Pass (pure A P) (pure B Q) :=
  ⟨p.transform,fun _ h => ⟨p.preserves _ h.down⟩⟩
theorem linkCompatible {P : A → Prop} {Q : B → Prop} {R : C → Prop}
    (p : Link.Pass P Q) (q : Link.Pass Q R) :
    fromLink (p.thenDo q) = (fromLink q).after (fromLink p) := rfl
end Research.Transform

namespace Research.Transform
open K76 K76.Shares K70.Rights

-- Two stateful services share a single world. A tag selects exactly one
-- owner to advance. The two proofs are joined under a global side condition.
structure PairState where
  w : Current
  a : Key
  b : Key

def joint (f : Part (n+1)) (s : PairState) :=
  valid s.w (add (full s.a) (add (full s.b) f))
def act (s : PairState) : Bool → PairState
  | false => ⟨advance s.w s.a,next s.a,s.b⟩
  | true => ⟨advance s.w s.b,s.a,next s.b⟩

theorem localStep (f : Part (n+1)) (s : PairState) (h : joint f s) (r : Bool) :
    joint f (act s r) := by
  cases r with
  | false => exact recover _ _ _ h
  | true =>
    unfold joint at h ⊢
    rw [swapOwners] at h ⊢
    exact recover _ _ _ h

theorem interleave (f : Part (n+1)) (s : PairState) (h : joint f s) (ops : List Bool) :
    joint f (ops.foldl act s) := by
  induction ops generalizing s with
  | nil => exact h
  | cons r _ ih => exact ih _ (localStep f s h r)

theorem commute (f : Part (n+1)) (s : PairState) (h : joint f s) :
    act (act s false) true = act (act s true) false := by
  have e := (separated s.w s.a s.b f h).2.2
  simp only [act,e]

theorem alias (f : Part (n+1)) (w : Current) (a : Key) :
    ¬ joint f ⟨w,a,a⟩ := fun h => (separated w a a f h).1 rfl

-- T5: an empty interface cannot distinguish Truth from False by operation laws.
def silent : Spec Unit where
  I := Unit
  api := { Cmd := fun _ => Empty, Reply := fun _ => Unit, next := fun _ _ => () }
  state _ := Unit
  rule := fun c => nomatch c
  mono := by intro _ c; cases c
  start := ()
  initial := ()
  see _ _ := ()

theorem silentGap : Nonempty (Verified silent silent) ∧
    ¬ Nonempty (Realization (pure Unit (fun _ => False))) :=
  ⟨⟨⟨_,identity silent⟩⟩,fun h => (math False).mp h⟩
end Research.Transform

namespace Research.Transform
open K76 K81 OpenBoundary
-- Lift a certificate to arbitrary clients with a selected final observation.
theorem observe {A B : Spec O} (v : Verified A B) {V : A.I → Type}
    (p : Comp A.api V A.start) (Q : ∀ i, V i → O → Prop)
    (h : wpOf A.rule (fun i x s => Q i x (A.see i s)) p A.initial) :
    wpOf B.rule (fun j x t => match x with
      | .back i a => Q i a (B.see _ t)) (lower v.1.code p)
      (v.2.start.symm ▸ B.initial) := by
  refine K81.lift v.2.valid p (fun i x s => Q i x (A.see i s)) _ ?_ v.2.init h
  intro i x s t r e
  change Q i x (B.see _ t)
  rwa [← v.2.visible i s t r]

-- Even an initialized monotone spec can demand an impossible guarantee.
def impossible : Spec Unit where
  I := Unit
  api := { Cmd := fun _ => Unit, Reply := fun _ => Unit, next := fun _ _ => () }
  state _ := Unit
  rule _ _ _ := True
  mono := by intros; trivial
  start := ()
  initial := ()
  see _ _ := ()
theorem notExecutable :
    Nonempty (Verified impossible impossible) ∧
    ¬ (∀ P : Unit → Prop, impossible.rule (i := ()) () () (fun r _ => P r) → ∃ r, P r) :=
  ⟨⟨⟨_,identity impossible⟩⟩,fun h => (h (fun _ => False) trivial).elim (fun _ e => e)⟩
end Research.Transform
