import research.Remaining

/-! Lemma discovery: fix a candidate and recover the weakest sufficient
predicate and the strongest reachable one, also for relational specs. -/
namespace Remaining.Law
variable {A S : Type}

structure Task (A S : Type) where
  init : S → Prop
  next : S → A → S
  accept : S → Prop

variable (m : Task A S)

def Safe (s : S) := ∀ w : List A, m.accept (w.foldl m.next s)
def Reach (s : S) := ∃ z, m.init z ∧ ∃ w : List A, w.foldl m.next z = s

def Closed (i : S → Prop) :=
  ∀ s, i s → ∀ a, i (m.next s a)

def Proof (i : S → Prop) :=
  (∀ s, m.init s → i s) ∧ Closed m i ∧ (∀ s, i s → m.accept s)

theorem safeClosed : Closed m (Safe m) :=
  fun _ h a w => h (a::w)

theorem reachClosed : Closed m (Reach m) := by
  rintro s ⟨z,h,w,rfl⟩ a
  exact ⟨z,h,w++[a],by simp⟩

theorem persists {i : S → Prop} (c : Closed m i) (s : S) (h : i s) (w : List A) :
    i (w.foldl m.next s) := by
  induction w generalizing s with
  | nil => exact h
  | cons a w ih => exact ih _ (c s h a)

theorem interval (i : S → Prop) :
    Proof m i ↔ (∀ s, Reach m s → i s) ∧ Closed m i ∧ (∀ s, i s → Safe m s) := by
  constructor
  · rintro ⟨base,c,post⟩
    refine ⟨?_,c,fun s h w => post _ (persists m c s h w)⟩
    rintro s ⟨z,h,w,rfl⟩
    exact persists m c z (base z h) w
  · rintro ⟨lo,c,hi⟩
    exact ⟨fun s h => lo s ⟨s,h,[],rfl⟩,c,fun s h => hi s h []⟩

theorem endpoints (ok : ∀ s, m.init s → Safe m s) :
    Proof m (Reach m) ∧ Proof m (Safe m) := by
  refine ⟨⟨fun s h => ⟨s,h,[],rfl⟩,reachClosed m,?_⟩,
    ⟨ok,safeClosed m,fun s h => h []⟩⟩
  rintro s ⟨z,h,w,rfl⟩
  exact ok z h w

-- The bounds alone do not guarantee preservation. A legal intermediate
-- state need not have been reached, and its successor can be excluded.
def gap : Task Unit Nat := ⟨(· = 0),fun s _ => if s = 0 then 0 else s+1,fun _ => True⟩

theorem nonunique :
    Proof gap (· = 0) ∧ Proof gap (fun _ => True) ∧
    (∀ s, Reach gap s → s ≤ 1) ∧ (∀ s, s ≤ 1 → Safe gap s) ∧
    ¬ Proof gap (· ≤ 1) := by
  have p : Proof gap (· = 0) := by
    refine ⟨fun _ h => h,?_,fun _ _ => trivial⟩
    rintro _ rfl _; rfl
  refine ⟨p,⟨fun _ _ => trivial,fun _ _ _ => trivial,fun _ _ => trivial⟩,
    fun s h => by rw [((interval gap _).mp p).1 s h]; decide,
    fun _ _ _ => trivial,fun h => ?_⟩
  have bad : 2 ≤ 1 := h.2.1 1 (by decide) ()
  contradiction

-- Two legal implementation families with identical pointwise output sets.
-- Retaining only those sets forgets inter-call commitments.
def fixed (f : Bool → Bool) := f true = f false
def varied (f : Bool → Bool) := f true ≠ f false

theorem forgotten :
    (∀ x y : Bool, (∃ f, fixed f ∧ f x = y) ∧ (∃ f, varied f ∧ f x = y)) ∧
    ¬ ∃ f, fixed f ∧ varied f := by
  constructor
  · intro x y
    refine ⟨⟨fun _ => y,rfl,rfl⟩,⟨fun a => if a = x then y else !y,?_,by simp⟩⟩
    cases x <;> cases y <;> simp [varied]
  · rintro ⟨f,h,no⟩; exact no h

end Remaining.Law
