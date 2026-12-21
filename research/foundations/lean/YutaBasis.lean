import Foundations.Behavior

namespace Yuta.Basis
open Behavior
variable {A X Y Z H T U : Type}

-- The semantic interface of a deterministic total history observer.
def residual (obs : List A → T) (past future : List A) := obs (past ++ future)
def advance (r : List A → T) (a : A) : List A → T := fun t => r (a :: t)

theorem derivative (obs : List A → T) (past : List A) (a : A) :
    residual obs (past ++ [a]) = advance (residual obs past) a := by
  funext t
  simp [residual,advance]

def Stable (s : List A → X) :=
  ∀ h k, s h = s k → ∀ a, s (h ++ [a]) = s (k ++ [a])
def Keeps (s : H → X) (g : H → T) := ∀ h k, s h = s k → g h = g k

theorem futureStable (g : List A → T) : Stable (residual g) := by
  intro h k e a
  rw [derivative,derivative,e]

theorem allSuffixes {s : List A → X} (ok : Stable s) {h k : List A}
    (e : s h = s k) (t : List A) : s (h ++ t) = s (k ++ t) := by
  induction t generalizing h k with
  | nil => simpa using e
  | cons a t ih => simpa using ih (ok h k e a)

-- Among incrementally maintainable summaries, the future profile forgets
-- as much as possible while retaining the current observation.
theorem coarsest (s : List A → X) (g : List A → T) (ok : Stable s) :
    Keeps s g ↔ Keeps s (residual g) := by
  constructor
  · intro h p q e
    funext t
    exact h _ _ (allSuffixes ok e t)
  · intro h p q e
    simpa [residual] using congrFun (h p q e) []

theorem combine (s : H → X) (g : H → T) (p : H → U) :
    Keeps s (fun h => (g h,p h)) ↔ Keeps s g ∧ Keeps s p := by
  constructor
  · intro c
    exact ⟨fun h k e => congrArg Prod.fst (c h k e),
      fun h k e => congrArg Prod.snd (c h k e)⟩
  · exact fun ⟨l,r⟩ h k e => Prod.ext (l h k e) (r h k e)

-- Exact information condition. Only reachable states require a translation.
abbrev Image (s : H → X) := {x : X // ∃ h, s h = x}
def point (s : H → X) (h : H) : Image s := ⟨s h,h,rfl⟩

theorem factor (s : H → X) (g : H → T) :
    Keeps s g ↔ ∃ m : Image s → T, ∀ h, m (point s h) = g h := by
  constructor
  · intro ok
    refine ⟨fun x => g (Classical.choose x.property),fun h => ?_⟩
    exact ok _ h (Classical.choose_spec (point s h).property)
  · rintro ⟨m,e⟩ h k same
    rw [← e h,← e k]
    exact congrArg m (Subtype.ext same)

theorem upgrade (s : H → X) (newState : H → Y) (view : Y → T) :
    (∃ m : Image s → Y, ∀ h, view (m (point s h)) = view (newState h)) ↔
    Keeps s (fun h => view (newState h)) := by
  constructor
  · rintro ⟨m,e⟩
    exact (factor ..).mpr ⟨fun x => view (m x),e⟩
  · intro ok
    exact ⟨fun x => newState (Classical.choose x.property),
      fun h => ok _ h (Classical.choose_spec (point s h).property)⟩

-- Arbitrary acceptable destinations: equality is too strong, pairwise
-- overlap too weak. There must be a single witness per reachable state.
theorem compatible (s : H → X) (allowed : H → Y → Prop) :
    (∃ m : Image s → Y, ∀ h, allowed h (m (point s h))) ↔
    ∀ x : Image s, ∃ y, ∀ h, s h = x.val → allowed h y := by
  constructor
  · rintro ⟨m,v⟩ x
    refine ⟨m x,fun h e => ?_⟩
    have eq : point s h = x := Subtype.ext e
    rw [← eq]
    exact v h
  · intro h
    exact ⟨fun x => Classical.choose (h x),
      fun p => Classical.choose_spec (h (point s p)) p rfl⟩

theorem allFutureRequests (s : H → X) :
    (∀ g : H → Bool, Keeps s g) ↔ Function.Injective s := by
  classical
  constructor
  · intro ok p q e
    have h := ok (fun x => decide (p = x)) p q e
    simpa using h
  · intro inj g h k e
    exact congrArg g (inj e)

-- Upgrade through any number of observations if the output view is sufficient.
theorem keepsChain {s : H → X} {g : H → Y} {p : H → Z}
    (a : Keeps s g) (b : Keeps g p) : Keeps s p :=
  fun h k e => b h k (a h k e)

-- Bridge to the project's pre-existing observational refinement interface.
def tests (g : List A → T) : Tests (List A) (List A × T) :=
  fun e h => residual g h e.1 = e.2

theorem exactObservation (g : List A → T) (h k : List A) :
    Refines (tests g) k h ↔ residual g h = residual g k := by
  constructor
  · intro r
    funext t
    exact (r (t,residual g h t) rfl).symm
  · intro eq e
    unfold tests
    rw [eq]
    exact id

-- Even if the possible outcomes agree, who chooses matters.
theorem control :
    (∃ choice : Bool, choice = true) ∧ ¬ (∀ choice : Bool, choice = true) :=
  ⟨⟨true,rfl⟩,fun h => Bool.noConfusion (h false)⟩

-- Two environments may each have a working artefact with no shared solution.
theorem scope :
    (∀ w : Bool, ∃ i : Bool, i = w) ∧ ¬ (∃ i : Bool, ∀ w, i = w) :=
  ⟨fun w => ⟨w,rfl⟩,fun ⟨_,h⟩ => Bool.noConfusion ((h true).symm.trans (h false))⟩
end Yuta.Basis

namespace Yuta.Basis
open Behavior

-- Sorts are boundaries. An allowed context may change the sort, and may
-- reject a component. Closure under composition is a stated hypothesis.
structure World (B : Type) where
  Obj : B → Type
  Exam : B → Type
  check : ∀ b, Tests (Obj b) (Exam b)
  allowed : ∀ i j, (Obj i → Option (Obj j)) → Prop
  unit : ∀ i, allowed i i some
  seq : ∀ {i j k p q}, allowed i j p → allowed j k q →
    allowed i k (fun x => (p x).bind q)

namespace World
variable {B : Type} (w : World B) {i j : B}
def better (a b : w.Obj i) :=
  ∀ k p, w.allowed i k p → ∀ e, pull p (w.check k e) b → pull p (w.check k e) a

theorem localTest {a b : w.Obj i} (r : w.better a b) :
    Refines (w.check i) a b := fun e => r i some (w.unit i) e

theorem trans {a b c : w.Obj i} (ab : w.better a b) (bc : w.better b c) :
    w.better a c := fun k p h e t => ab k p h e (bc k p h e t)

-- If all-success is an available test, successful plugging is itself observable.
theorem linked {a b : w.Obj i} (r : w.better a b)
    {p} (ok : w.allowed i j p) (live : ∃ e, ∀ x, w.check j e x)
    {y} (s : p b = some y) : ∃ x, p a = some x ∧ w.better x y := by
  obtain ⟨e,h⟩ := live
  have t := r j p ok e (by simpa [pull,s,accepts] using h y)
  cases eq : p a with
  | none => simp [pull,eq,accepts] at t
  | some x =>
    refine ⟨x,rfl,fun k q oq f hy => ?_⟩
    have m := r k _ (w.seq ok oq) f
    simpa only [pull,eq,s,Option.bind_some] using
      (m (by simpa only [pull,s,Option.bind_some] using hy))

-- Every locally sound relation that preserves successful wiring is included.
theorem greatest (R : ∀ b, w.Obj b → w.Obj b → Prop)
    (sound : ∀ b a c, R b a c → Refines (w.check b) a c)
    (cong : ∀ i j p, w.allowed i j p → ∀ a b y, R i a b → p b = some y →
      ∃ x, p a = some x ∧ R j x y)
    {a b : w.Obj i} (h : R i a b) : w.better a b := by
  intro k p ok e t
  cases v : p b with
  | none => simp [pull,v,accepts] at t
  | some y =>
    obtain ⟨x,u,r⟩ := cong _ _ _ ok _ _ _ h v
    simp only [pull,v,accepts] at t
    simpa only [pull,u,accepts] using sound k _ _ r e t
end World
end Yuta.Basis

namespace Yuta.Basis.Recovery
inductive Event where | fail | pass
inductive Status where | ordinary | failed | recovered
  deriving DecidableEq
open Event Status

def update : Status → Event → Status
  | _, fail => failed
  | failed, pass => recovered
  | _, pass => ordinary

def track (h : List Event) := h.foldl update ordinary
def now (h : List Event) : Bool := decide (track h = recovered)
def old (h : List Event) : Bool := decide (h.length % 2 = 1)
def augmented (h : List Event) := (old h,track h)

theorem stable : Stable track := by
  intro h k e a
  simp only [track,List.foldl_append,List.foldl] at *
  rw [e]

theorem sufficient : Keeps track (residual now) := by
  apply (coarsest track now stable).mp
  intro h k e
  simp [now,e]

theorem statusMinimal (s : List Event → X) (ok : Stable s) (readable : Keeps s now) :
    Keeps s track := by
  intro h k e
  have cur := readable h k e
  have next := readable _ _ (ok h k e pass)
  simp only [now,track,List.foldl_append,List.foldl] at cur next ⊢
  cases h1 : h.foldl update ordinary <;> cases k1 : k.foldl update ordinary <;>
    simp_all [update]

theorem oldInadequate : ¬ Keeps old now := by
  intro h
  exact Bool.noConfusion (h [pass,pass] [fail,pass] rfl)

theorem currentNotFuture : ¬ Keeps (fun h => (old h,now h)) (residual now) := by
  intro h
  exact Bool.noConfusion (congrFun (h [pass,pass] [fail,fail] rfl) [pass])

theorem oneBitImpossible (bit : List Event → Bool)
    (ok : Stable (fun h => (old h,bit h))) :
    ¬ Keeps (fun h => (old h,bit h)) now := by
  intro h
  have m := statusMinimal _ ok h
  have sep (a b : List Event) (len : old a = old b) (diff : track a ≠ track b) :
      bit a ≠ bit b := fun eq => diff (m a b (Prod.ext len eq))
  have x := sep [pass,pass] [fail,pass] rfl (by decide)
  have y := sep [pass,pass] [fail,fail] rfl (by decide)
  have z := sep [fail,pass] [fail,fail] rfl (by decide)
  cases a : bit [pass,pass] <;> cases b : bit [fail,pass] <;>
    cases c : bit [fail,fail] <;> simp_all

theorem enough : Stable augmented ∧ Keeps augmented now := by
  constructor
  · intro h k e a
    have eq := congrArg Prod.fst e
    have m : h.length % 2 = k.length % 2 := by
      simp [augmented,old] at eq
      omega
    apply Prod.ext
    · simp [augmented,old,List.length_append,Nat.add_mod,m]
    · exact stable h k (congrArg Prod.snd e) a
  · intro h k e
    have z : track h = track k := congrArg Prod.snd e
    simp [now,z]
end Yuta.Basis.Recovery
#print axioms Yuta.Basis.World.linked
#print axioms Yuta.Basis.World.greatest
#print axioms Yuta.Basis.upgrade
#print axioms Yuta.Basis.Recovery.oneBitImpossible
