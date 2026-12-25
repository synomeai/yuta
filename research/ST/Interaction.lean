import research.ST.Context

namespace StateReview
open Research.K76 B57
variable {I : Type} {J : Interface I} {S T U V : I → Type}
  {i : I} {A B X Y Z : Type}

-- ST4. Both sides must stop together or agree on the answer and next index.
inductive AnswerRel (R : ∀ i, S i → T i → Prop) (c : J.Cmd i) :
    Option (Σ r : J.Reply c, S (J.next c r)) →
    Option (Σ r : J.Reply c, T (J.next c r)) → Prop where
  | wait : AnswerRel R c none none
  | commit (r : J.Reply c) {s t} (ok : R (J.next c r) s t) :
      AnswerRel R c (some ⟨r,s⟩) (some ⟨r,t⟩)

def Matches (R : ∀ i, S i → T i → Prop) (f : Step J S) (g : Step J T) :=
  ∀ i (c : J.Cmd i) s t, R i s t → AnswerRel R c (f c s) (g c t)

inductive CutRel (R : ∀ i, S i → T i → Prop) : Rest J S V → Rest J T V → Prop where
  | same {i s t} (p : Comp J V i) (n : Nat) (ok : R i s t) :
      CutRel R ⟨i,s,p,n⟩ ⟨i,t,p,n⟩

theorem cuts {R : ∀ i, S i → T i → Prop} {f : Step J S} {g : Step J T}
    (sim : Matches R f g) (n : Nat) (p : Comp J V i) {s t} (h : R i s t) :
    CutRel R (drive f n s p) (drive g n t p) := by
  induction n generalizing i with
  | zero => exact .same p 0 h
  | succ n ih =>
    cases p with
    | ret v => exact .same (.ret v) _ h
    | ask c k =>
      rw [drive,drive]
      generalize e : f c s = a
      generalize d : g c t = b
      have m := sim i c s t h
      change AnswerRel R c (f c s) (g c t) at m
      rw [e,d] at m
      cases m with
      | wait => exact .same (.ask c k) _ h
      | commit r ok => exact ih (k r) ok

theorem resumed {R : ∀ i, S i → T i → Prop} {f : Step J S} {g : Step J T}
    (sim : Matches R f g) (n : Nat) {p : Rest J S V} {q : Rest J T V}
    (h : CutRel R p q) : CutRel R (resume f n p) (resume g n q) := by
  cases h with
  | same p m h => exact cuts sim (m+n) p h

-- ST5. A value can be erased from a deterministic observation exactly
-- when all representatives of its public view agree (on reachable views).
def image (e : X → Y) := {y : Y // ∃ x, e x = y}
def hide (e : X → Y) (x : X) : image e := ⟨e x,x,rfl⟩

theorem factor (e : X → Y) (obs : X → Z) :
    (∃ run : image e → Z, ∀ x, run (hide e x) = obs x) ↔
      ∀ x y, e x = e y → obs x = obs y := by
  constructor
  · rintro ⟨run,h⟩ x y eq
    rw [← h x, ← h y]
    exact congrArg run (Subtype.ext eq)
  · intro h
    exact ⟨fun v => obs (Classical.choose v.property),
      fun x => h _ x (Classical.choose_spec (hide e x).property)⟩

-- Equal replies alone do not support erasure: a hidden bit changes the next state.
def leak (s : Bool × Bool) := ((), s.2)
example : ¬ ∃ run : image (@Prod.fst Bool Bool) → Unit × Bool,
    ∀ x, run (hide Prod.fst x) = leak x := by
  rw [factor]
  intro h
  have bad := h (false,true) (false,false) rfl
  contradiction

section Static
open YutaCore YutaUsage ModuleBoundary
-- Use the real type conversion, budget and erasure plan. Neither source
-- conversion nor specialization reads the state of the running program.
theorem specialize {G H : ModuleBoundary.Interface} (k : Component G H)
    {x a b : Term H.n} {p : Plan H.n}
    (ok : Accepted H.ctx x a p) (e : YutaCore.Join a b) :
    Accepted G.ctx (sub k.term x) (sub k.term a) (p.replace k.plan) ∧
    YutaCore.Join (sub k.term a) (sub k.term b) ∧
    (p.replace k.plan).demand = act (Plan.columns k.plan) p.demand := by
  obtain ⟨z,ha,hb⟩ := e
  exact ⟨k.fill ok, ⟨_,ha.subst k.term,hb.subst k.term⟩, Plan.replaceDemand _ _⟩
end Static

-- ST6. The contract can allow many implementations. Proof is a field of Real.
def combine {P : X → Y → Prop} {Q : Y → Z → Prop}
    (u : Real P) (v : Real Q) : Real (relSeq P Q) :=
  ⟨v.code ∘ u.code,fun x => ⟨_,u.sound x,v.sound _⟩⟩

def refines (P Q : X → Y → Prop) := ∀ x y, P x y → Q x y

theorem substitutable {P P' : X → Y → Prop} {Q Q' : Y → Z → Prop}
    (p : refines P' P) (q : refines Q' Q) :
    refines (relSeq P' Q') (relSeq P Q) := by
  rintro x z ⟨y,a,b⟩
  exact ⟨y,p x y a,q y z b⟩

-- Composition of representation changes, including blocked steps.
theorem composeMatch {R : ∀ i, S i → T i → Prop} {L : ∀ i, T i → U i → Prop}
    {f : Step J S} {g : Step J T} {h : Step J U}
    (p : Matches R f g) (q : Matches L g h) :
    Matches (fun i => relSeq (R i) (L i)) f h := by
  rintro i c s u ⟨t,a,b⟩
  have m := p i c s t a
  have n := q i c t u b
  change AnswerRel R c (f c s) (g c t) at m
  change AnswerRel L c (g c t) (h c u) at n
  change AnswerRel _ c (f c s) (h c u)
  generalize f c s = x at *
  generalize g c t = y at *
  generalize h c u = z at *
  cases m with
  | wait => cases n; exact .wait
  | commit r a => cases n with
    | commit _ b => exact .commit r ⟨_,a,b⟩

-- Losing the private intermediate witness independently breaks composition.
example : (∃ b : Bool, b = true) ∧ (∃ b : Bool, b = false) ∧
    ¬relSeq (fun _ b => b = true) (fun b _ => b = false) () () := by
  exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,by rintro ⟨_,rfl,h⟩; contradiction⟩

-- Inclusion alone accepts an implementation which never returns.
example : refines (fun _ _ : Unit => False) (graph id) ∧
    ¬ Nonempty (Real (fun _ _ : Unit => False)) :=
  ⟨fun _ _ bad => bad.elim, fun ⟨u⟩ => u.sound ()⟩
end StateReview
