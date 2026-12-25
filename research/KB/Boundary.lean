import research.UK1.Boundary
namespace KB
open ModuleBoundary UK1 YutaCore YutaUsage
variable {A B C D : Interface}
-- Residual obligations after two partial choices
theorem stages (R : Rule C) (f : Component A B) (g : Component B C) :
    pull (pull R g) f = pull R (chain f g) := by
  funext X u
  unfold pull
  rw [associative]
def transfer (R : Rule B) (f g : Component A B) :=
  ∀ X (u : Component X A), pull R f X u → pull R g X u
theorem keep (R : Rule B) (f g : Component A B) (t : transfer R f g)
    (v : Component D A) : transfer R (chain v f) (chain v g) := by
  intro X u
  unfold pull
  rw [← associative, ← associative]
  exact t X (chain u v)
theorem substituteAll (R : Rule B) (stable : Stable R) (f : Component A B) :
    R A f ↔ ∀ X (u : Component X A), pull R f X u := by
  constructor
  · exact fun h X u => stable A X u f h
  · intro h
    simpa [pull,left_id] using h A (ident A)
-- Exactly when the verifier can forget metadata
theorem forget {P Q : Type} (view : P → Q) (ok : P → Prop) :
    (∃ test : Q → Prop, ∀ p, ok p ↔ test (view p)) ↔
    ∀ p q, view p = view q → (ok p ↔ ok q) := by
  constructor
  · rintro ⟨test,h⟩ p q e
    rw [h p,h q,e]
  · intro h
    refine ⟨fun q => ∃ p, view p = q ∧ ok p, fun p => ?_⟩
    exact ⟨fun hp => ⟨p,rfl,hp⟩,fun ⟨x,e,hx⟩ => (h x p e).mp hx⟩
theorem external (X : Type) (x : X) :
    ¬ ∃ test : X → Prop, ∀ p : X × Bool, (p.2 = true ↔ test p.1) := by
  rintro ⟨t,h⟩
  have bad : false = true := (h (x,false)).mpr ((h (x,true)).mp rfl)
  contradiction
-- Type T : U2, erased witness w : T
def spec : Interface where
  n := 2
  ctx := .bind (.bind .nil .index (.univ 2)) (.pass .erased) (.var 0)
  formed := .bind (.bind .nil ⟨3,_,.univ,_,.refl,.refl⟩) ⟨2,_,.var 0,_,.refl,.refl⟩
  valid := .bind (.bind .nil trivial trivial) trivial (by intro h; cases h)
def residual : Interface := UK1.slot (.pass .erased)
def trial (k : Nat) := do
  let f ← certify 32 ModuleBoundary.empty residual (fun _ => .univ 0)
  let g ← certify 32 residual spec (fun i => if i.val == 0 then .var (0 : Fin 1) else .univ k)
  let h := chain f g
  let _ ← certify 32 ModuleBoundary.empty spec h.term
  pure true
#eval [0,1,2].map fun k => match trial k with
  | .ok _ => "ok"
  | .error e => reprStr e
#print axioms stages
#print axioms keep
#print axioms substituteAll
#print axioms forget
#print axioms external
end KB
namespace More
open YutaCore YutaUsage ModuleBoundary
def ty (v : Bool) : Term 0 :=
  if v then .pi .once (.pass .linear) (.univ 1) (.univ 1) else .univ 1
def witness (v : Bool) : Term 0 :=
  if v then .lam .once (.pass .linear) (.univ 1) (.var 0) else .univ 0
def pair (v w : Bool) :=
  certify 32 ModuleBoundary.empty KB.spec (fun i => if i.val == 0 then witness w else ty v)
#eval [false,true].map fun v => [false,true].map fun w =>
  match pair v w with
  | .ok _ => "ok"
  | .error e => reprStr e
-- A component with residual requirements and an open module can have identical syntax
inductive Status where | closed | conditional | pending deriving Repr
def status (external todo : Nat) :=
  if todo > 0 then Status.pending else if external > 0 then .conditional else .closed
theorem roles : ¬ ∃ classify : Nat → Status, ∀ a b, classify (a+b) = status a b := by
  rintro ⟨c,h⟩
  have a : c 1 = .conditional := h 1 0
  have b : c 1 = .pending := h 0 1
  rw [a] at b
  contradiction
-- Guard on an erased requirement has identical term representation
theorem sameTerm (x : Component KB.residual KB.spec) :
    ¬ ∃ classify : Component KB.residual KB.spec → Status, ∀ a b : Nat,
      a+b = 1 → classify x = status a b := by
  rintro ⟨c,h⟩
  have a : c x = .conditional := h 1 0 rfl
  have b : c x = .pending := h 0 1 rfl
  rw [a] at b
  contradiction
#print axioms sameTerm
end More
namespace Last
open ModuleBoundary UK1
-- Closed tests permit an invalid replacement of open guarantees
theorem closedNotEnough :
    (∀ x : Closed one, greatest anyClosed ModuleBoundary.empty x →
      least anyClosed ModuleBoundary.empty x) ∧
    ¬ (∀ X (x : Component X one), greatest anyClosed X x → least anyClosed X x) := by
  obtain ⟨_,_,eq,_,no,yes⟩ := separation
  exact ⟨by rw [eq]; exact fun _ h => h, fun h => no (h _ _ yes)⟩
-- Explicit implementation and proof slots vs a constrained binding
variable {I : Type} (P : I → Prop)
theorem both (candidate : I → Prop) :
    (∃ i, candidate i ∧ P i) ↔ Nonempty { t : { i // P i } // candidate t.val } := by
  constructor
  · rintro ⟨i,h,p⟩
    exact ⟨⟨⟨i,p⟩,h⟩⟩
  · rintro ⟨⟨⟨i,p⟩,h⟩⟩
    exact ⟨i,h,p⟩
theorem changeLaw (f g : I → I) :
    (∀ x, P (f x) → P (g x)) ↔
    ∀ Q : I → Prop, (∀ x, Q x → P (f x)) → ∀ x, Q x → P (g x) := by
  constructor
  · exact fun h _ ok x q => h x (ok x q)
  · exact fun h => h (fun x => P (f x)) (fun _ p => p)
theorem transferAll {A B : Interface} (f g : Component A B) :
    (∀ R : Rule B, Stable R → KB.transfer R f g) ↔
      ∃ v : Component A A, chain v f = g ∧
        ∀ X (u : Component X A), ∃ w : Component X X, chain w (chain u f) = chain u g := by
  constructor
  · intro h
    have fac : ∀ X (u : Component X A), ∃ w : Component X X, chain w (chain u f) = chain u g := by
      intro X u
      let R : Rule B := fun Y t => ∃ w : Component Y X, chain w (chain u f) = t
      have st : Stable R := by
        rintro Y Z v t ⟨w,rfl⟩
        exact ⟨chain v w,associative _ _ _⟩
      exact h R st X u ⟨ident X,left_id _⟩
    have a := fac A (ident A)
    rw [left_id,left_id] at a
    exact ⟨a.choose,a.choose_spec,fac⟩
  · rintro ⟨_,_,fac⟩ R st X u h
    obtain ⟨w,e⟩ := fac X u
    unfold pull
    rw [← e]
    exact st _ _ w _ h
#print axioms transferAll
#print axioms closedNotEnough
#print axioms both
#print axioms changeLaw
end Last
#guard [0,1,2].map (fun k => (KB.trial k).isOk) == [false,true,false]
#guard [false,true].all (fun v => [false,true].all (fun w => (More.pair v w).isOk == (v == w)))
