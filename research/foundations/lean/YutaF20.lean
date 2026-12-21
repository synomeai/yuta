import Foundations.Behavior
import Foundations.F12
import K10.Zero.Transport

namespace Yuta.F20

-- A bounded interaction protocol. The environment's hidden world is an
-- initial state, possibly including a complete script of future replies.
inductive Plan (Q R A : Type) where
  | done (a : A)
  | ask (q : Q) (next : R → Plan Q R A)

variable {W Q R A B C I J : Type}

def play (step : W → Q → R × W) : Plan Q R A → W → List (Q × R) × A
  | .done a, _ => ([], a)
  | .ask q k, w =>
    let (r,w') := step w q
    let (t,a) := play step (k r) w'
    ((q,r)::t, a)

-- Worlds with identical one-step replies at every reachable pair cannot
-- be distinguished by any such tree. The world itself is not an argument to k.
theorem indistinguishable (step : W → Q → R × W) (rel : W → W → Prop)
    (sim : ∀ u v, rel u v → ∀ q, (step u q).1 = (step v q).1 ∧
        rel (step u q).2 (step v q).2)
    (p : Plan Q R A) (u v : W) (h : rel u v) :
    play step p u = play step p v := by
  induction p generalizing u v with
  | done => rfl
  | ask q k ih =>
    obtain ⟨e,r⟩ := sim u v h q
    simp only [play]
    rw [e, ih _ _ _ r]

-- A family of complete behaviours indexed by one choice of implementation.
abbrev Family (I W A : Type) := I → W → A
def fits (E : W → Prop) (g : W → A → Prop) (f : W → A) :=
  ∀ w, E w → g w (f w)
def can (E : W → Prop) (f : Family I W A) (g : W → A → Prop) :=
  ∃ i, fits E g (f i)
def covers (E : W → Prop) (f : Family I W A) (h : Family J W A) :=
  ∀ i, ∃ j, ∀ w, E w → f i w = h j w

-- All relational goals, including a goal isolating a single behaviour.
theorem exactTests (E : W → Prop) (f : Family I W A) (h : Family J W A) :
    covers E f h ↔ ∀ g, can E f g → can E h g := by
  constructor
  · rintro c g ⟨i,t⟩
    obtain ⟨j,m⟩ := c i
    exact ⟨j, fun w hw => m w hw ▸ t w hw⟩
  · intro t i
    exact t (fun w a => f i w = a) ⟨i, fun _ _ => rfl⟩

-- Parallel observation of two components facing the SAME environment.
def pair (f : Family I W A) (h : Family J W B) : Family (I × J) W (A × B) :=
  fun ij w => (f ij.1 w, h ij.2 w)

theorem pairMono {E : W → Prop} {I' J' : Type}
    {f : Family I W A} {f' : Family I' W A} {h : Family J W B} {h' : Family J' W B}
    (l : covers E f f') (r : covers E h h') :
    covers E (pair f h) (pair f' h') := by
  rintro ⟨i,j⟩
  obtain ⟨a,ha⟩ := l i
  obtain ⟨b,hb⟩ := r j
  exact ⟨(a,b), fun w hw => Prod.ext (ha w hw) (hb w hw)⟩

-- Exact residual for a hole against every allowed partner.
def need (S : I → J → Prop) (right : J → Prop) (i : I) :=
  ∀ j, right j → S i j

theorem residual (S : I → J → Prop) (L : I → Prop) (R' : J → Prop) :
    (∀ i j, L i → R' j → S i j) ↔ ∀ i, L i → need S R' i :=
  ⟨fun h i hi j hj => h i j hi hj, fun h i j hi hj => h i hi j hj⟩

-- A budget is observable if included in A or checked separately.
theorem hide {E : W → Prop} {f : Family I W A} {h : Family J W A}
    (c : covers E f h) (view : A → B) :
    covers E (fun i w => view (f i w)) (fun j w => view (h j w)) :=
  fun i => (c i).imp fun _ eq w hw => congrArg view (eq w hw)

end Yuta.F20

namespace Yuta.F20
open Research K76 K81 K81.Ticket K84 K10 K10.Retry K10.Storage F12

-- Real F12 lowering, quantified over arbitrary host response policies and
-- arbitrary predicates on the entire (including failed) execution result.
theorem compileGoal (dev : Device) (q : Request) (p : Source i)
    (ok : audit p = true) (l : Ledger) (s : dev.State)
    (E : (Nat → Bool) → Prop)
    (g : (Nat → Bool) → Option (List (Option Bool) × (Result Receipt × Ledger) × dev.State) → Prop) :
    fits E g (fun host => exec dev q host (emit p) l s) ↔
    fits E g (fun host => run (attach dev q (K9.vm Receipt host)) p (l,s)) := by
  simp only [fits, F12.correct dev q _ p ok l s]

open K1 Mixed UseTree K10.Z.Transport
theorem resourceGoal {n m : Nat} (G : K10.Z.Env n) (H : K10.Z.Env m)
    (M : Mat D m n) :
    verify G H M = true ↔ fits (legal G) (fun _ y => legal H y) (act M) :=
  verify_exact
end Yuta.F20

namespace Yuta.F20
variable {W Q R A : Type}

def Within : Nat → Plan Q R A → Prop
  | _, .done _ => True
  | 0, .ask _ _ => False
  | n+1, .ask _ k => ∀ r, Within n (k r)

abbrev Goal (W Q R A : Type) := W → List (Q × R) × A → Prop

-- The continuation only needs to work for predecessors that generated r.
-- Quantifying over all predecessors retains their obligations after merging.
def after (step : W → Q → R × W) (g : Goal W Q R A) (q : Q) (r : R) :
    Goal W Q R A :=
  fun w' z => ∀ w, step w q = (r,w') → g w ((q,r)::z.1,z.2)

def solve (step : W → Q → R × W) : Nat → Goal W Q R A → Prop
  | 0, g => ∃ a, ∀ w, g w ([],a)
  | n+1, g => (∃ a, ∀ w, g w ([],a)) ∨
      ∃ q, ∀ r, solve step n (after step g q r)

theorem askLaw (step : W → Q → R × W) (g : Goal W Q R A) (q : Q)
    (k : R → Plan Q R A) :
    (∀ w, g w (play step (.ask q k) w)) ↔
    ∀ r w', after step g q r w' (play step (k r) w') := by
  constructor
  · intro h r w' w e
    simpa only [play,e] using h w
  · intro h w
    exact h (step w q).1 (step w q).2 w rfl

theorem synthesis (step : W → Q → R × W) (n : Nat) (g : Goal W Q R A) :
    solve step n g ↔ ∃ p, Within n p ∧ ∀ w, g w (play step p w) := by
  induction n generalizing g with
  | zero =>
    constructor
    · rintro ⟨a,h⟩
      exact ⟨.done a, trivial, h⟩
    · rintro ⟨p,h,t⟩
      cases p with
      | done a => exact ⟨a,t⟩
      | ask => exact False.elim h
  | succ n ih =>
    rw [solve]
    constructor
    · rintro (⟨a,h⟩ | ⟨q,h⟩)
      · exact ⟨.done a,trivial,h⟩
      · have branches := fun r => (ih _).mp (h r)
        exact ⟨.ask q (fun r => Classical.choose (branches r)),
          fun r => (Classical.choose_spec (branches r)).1,
          (askLaw step g q _).mpr fun r => (Classical.choose_spec (branches r)).2⟩
    · rintro ⟨p,h,t⟩
      cases p with
      | done a => exact Or.inl ⟨a,t⟩
      | ask q k =>
        exact Or.inr ⟨q,fun r => (ih _).mpr ⟨k r,h r,(askLaw step g q k).mp t r⟩⟩

#print axioms synthesis
#print axioms exactTests
#print axioms compileGoal
#print axioms resourceGoal
end Yuta.F20

namespace Yuta.F20
variable {I J K : Type}

-- A shared static interface label must distinguish incompatible choices.
def blocks (S : I → J → Prop) (L : K → I → Prop) (R : K → J → Prop) :=
  ∀ i j, S i j ↔ ∃ k, L k i ∧ R k j

theorem labelBound {S : I → J → Prop} {L : K → I → Prop} {R : K → J → Prop}
    (b : blocks S L R) {T : Type} (x : T → I) (y : T → J)
    (ok : ∀ t, S (x t) (y t))
    (apart : ∀ t u, S (x t) (y u) → t = u) :
    ∃ tag : T → K, Function.Injective tag := by
  have witness := fun t => (b _ _).mp (ok t)
  refine ⟨fun t => Classical.choose (witness t), ?_⟩
  intro t u e
  apply apart
  apply (b _ _).mpr
  refine ⟨Classical.choose (witness t), (Classical.choose_spec (witness t)).1, ?_⟩
  change Classical.choose (witness t) = Classical.choose (witness u) at e
  rw [e]
  exact (Classical.choose_spec (witness u)).2

-- Always sufficient, but can reveal an entire implementation.
theorem leftLabel (S : I → J → Prop) :
    blocks S (fun k i => k = i) S := by
  intro i j
  constructor
  · exact fun h => ⟨i,rfl,h⟩
  · rintro ⟨_,rfl,h⟩
    exact h

-- A separate typed intermediate environment for each label is sound.
open Research K76 K81 K81.Ticket K84 K10 K10.Retry K10.Storage F12
open K1 Mixed UseTree K10.Z.Transport
theorem indexedLink {n m p : Nat} (G : K10.Z.Env n) (J' : K10.Z.Env p)
    (H : K → K10.Z.Env m) (M : Mat D m n) (N : Mat D p m)
    (ok : ∃ k, verify G (H k) M = true ∧ verify (H k) J' N = true) :
    verify G J' (mul N M) = true := by
  obtain ⟨_,l,r⟩ := ok
  exact verify_exact.mpr ((verify_exact.mp l).comp (verify_exact.mp r))

#print axioms labelBound
#print axioms indexedLink
end Yuta.F20

namespace Yuta.F20
open Behavior
variable {I W A : Type}

theorem refinement (E : W → Prop) (old new : Family I W A) :
    Refines (fun g f => can E f g) new old ↔ covers E old new :=
  (exactTests E old new).symm

-- Principally generated tests: accept precisely the upgrades of a given part.
-- A whole test can be a union of these tests, even if not itself a local test.
theorem contextual {X Y V : Type} (small : Tests X V)
    (plug : X → Option Y) (goal : Y → Prop) :
    (∀ a b, Refines small b a → pull plug goal a → pull plug goal b) ↔
    ∀ b, pull plug goal b ↔ ∃ a, pull plug goal a ∧ Refines small b a := by
  constructor
  · intro h b
    exact ⟨fun t => ⟨b,t,fun _ x => x⟩,fun ⟨a,t,r⟩ => h a b r t⟩
  · intro h a b r t
    exact (h b).mpr ⟨a,t,r⟩

theorem wireBits : blocks works (fun k i => k = i) (fun k j => k = j) := by
  intro i j
  cases i <;> cases j <;> simp [works,accepts,wire]

theorem wireLower {K : Type} {L R : K → Bool → Prop} (b : blocks works L R) :
    ∃ tag : Bool → K, Function.Injective tag := by
  apply labelBound b id id
  · intro t; simp [works,accepts,wire]
  · intro t u; cases t <;> cases u <;> simp [works,accepts,wire]

-- Full future equivalence forces a unique migration. Reading alone does
-- not distinguish new states 0 and 1, but a write followed by a read does.
theorem migration (s t : Nat) :
    (∀ xs, Behavior.run Nat.pred t xs = Behavior.run id s xs) ↔ t = s+1 := by
  constructor
  · intro h
    simpa [Behavior.run] using h [.write,.read]
  · rintro rfl
    exact shifted s

theorem twoSteps (s t : Nat) :
    (∀ xs, Behavior.run Nat.pred t xs = Behavior.run id s xs) ↔
    Behavior.run Nat.pred t [.write,.read] = Behavior.run id s [.write,.read] := by
  rw [migration]
  simp [Behavior.run]

#print axioms migration
#print axioms wireLower
end Yuta.F20

namespace Yuta.F20
open Behavior

-- A component exposes two independent flags. Either flag suffices to pass.
def flagTest : Tests (Bool × Bool) Bool :=
  fun e a => (if e then a.1 else a.2) = true
def anyFlag : Tests (Bool × Bool) Unit :=
  fun _ a => a.1 = true ∨ a.2 = true

theorem flagsSafe (a b : Bool × Bool) (r : Refines flagTest b a) :
    pull some (anyFlag ()) a → pull some (anyFlag ()) b := by
  intro h
  exact Or.imp (r true) (r false) h

theorem flagsNotReflected : ¬ Reflects flagTest anyFlag some := by
  intro h
  obtain ⟨e,he⟩ := h ()
  cases e with
  | false => exact Bool.noConfusion ((he (true,false)).mpr (.inl rfl))
  | true => exact Bool.noConfusion ((he (false,true)).mpr (.inr rfl))
end Yuta.F20
