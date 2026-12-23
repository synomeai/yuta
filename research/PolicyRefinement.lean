/- B4.3b. A contract lists permitted (observation, next abstract state)
   pairs. Private states can remember strictly more than the contract. -/
namespace PolicyRefinement
variable {S C D A O : Type}

abbrev Policy (S A O : Type) := S → A → O → S → Prop
abbrev Machine (C A O : Type) := C → A → O × C

def Preserves (p : Policy S A O) (f : Machine C A O) (view : C → S) (c : C) : Prop :=
  ∀ a, p (view c) a (f c a).1 (view (f c a).2)

-- The safety statement includes the claimed abstraction at every prefix.
def Follows (p : Policy S A O) (f : Machine C A O) (view : C → S) :
    C → List A → Prop
  | _, [] => True
  | c, a::as => p (view c) a (f c a).1 (view (f c a).2) ∧
      Follows p f view (f c a).2 as

inductive Reach (f : Machine C A O) (start : C) : C → Prop
  | init : Reach f start start
  | step {c} : Reach f start c → (a : A) → Reach f start (f c a).2

theorem local_iff_all (p : Policy S A O) (f : Machine C A O) (v : C → S) (start : C) :
    (∀ c, Reach f start c → Preserves p f v c) ↔
    (∀ as, Follows p f v start as) := by
  constructor
  · intro step as
    suffices ∀ c, Reach f start c → Follows p f v c as from this start .init
    induction as with
    | nil => exact fun _ _ => True.intro
    | cons a as ih => exact fun c h => ⟨step c h a, ih _ (.step h a)⟩
  · intro all c reach a
    have atC : ∀ xs, Follows p f v c xs := by
      induction reach with
      | init => exact all
      | step _ b ih => exact fun xs => (ih (b::xs)).2
    exact (atC [a]).1

-- A deterministic policy fixes observable traces only on the same abstract
-- state. A relational policy can admit different traces from that state.
def Functional (p : Policy S A O) : Prop :=
  ∀ s a o t o' t', p s a o t → p s a o' t' → o = o' ∧ t = t'

def observe (f : Machine C A O) : C → List A → List O
  | _, [] => []
  | c, a::as => (f c a).1 :: observe f (f c a).2 as

theorem same_observations {p : Policy S A O} (det : Functional p)
    {f : Machine C A O} {g : Machine D A O} {v : C → S} {w : D → S}
    (hf : ∀ c, Preserves p f v c) (hg : ∀ d, Preserves p g w d)
    (c : C) (d : D) (eq : v c = w d) (xs : List A) :
    observe f c xs = observe g d xs := by
  induction xs generalizing c d with
  | nil => rfl
  | cons a as ih =>
    have h := hf c a
    rw [eq] at h
    obtain ⟨out,next⟩ := det _ _ _ _ _ _ h (hg d a)
    simp only [observe, out, ih _ _ next]

-- The new machine must be safe from the migrated state (including states
-- not reached from its own default initialization).
theorem after_migration {p : Policy S A O} {g : Machine D A O}
    (v : C → S) (w : D → S) (move : C → D)
    (same : ∀ c, w (move c) = v c)
    (safe : ∀ c d, Reach g (move c) d → Preserves p g w d) (c : C) :
    w (move c) = v c ∧ ∀ xs, Follows p g w (move c) xs :=
  ⟨same c, (local_iff_all p g w _).mp (safe c)⟩

end PolicyRefinement

namespace PolicyRefinement
variable {S C A O : Type}

-- An abstract state need not be uniquely recoverable from a private one.
-- For this checker only, each observed reply determines the next public state.
def NextUnique (p : Policy S A O) : Prop :=
  ∀ s a o t t', p s a o t → p s a o t' → t = t'

def Permitted (p : Policy S A O) : S → List A → List O → Prop
  | _, [], [] => True
  | s, a::as, o::os => ∃ t, p s a o t ∧ Permitted p t as os
  | _, _, _ => False

def Simulation (p : Policy S A O) (f : Machine C A O) (r : S → C → Prop) : Prop :=
  ∀ s c, r s c → ∀ a, ∃ t, p s a (f c a).1 t ∧ r t (f c a).2

theorem trace_sound {p : Policy S A O} {f : Machine C A O} {r : S → C → Prop}
    (sim : Simulation p f r) {s c} (h : r s c) (xs : List A) :
    Permitted p s xs (observe f c xs) := by
  induction xs generalizing s c with
  | nil => exact True.intro
  | cons a as ih =>
    obtain ⟨t,ok,rel⟩ := sim s c h a
    exact ⟨t,ok,ih rel⟩

-- Completeness for total deterministic implementations. The witness here
-- relates states by every future observation, without a finite-state bound.
theorem trace_complete {p : Policy S A O} (det : NextUnique p) (f : Machine C A O) :
    Simulation p f (fun s c => ∀ xs, Permitted p s xs (observe f c xs)) := by
  intro s c h a
  obtain ⟨t,ok,_⟩ := h [a]
  refine ⟨t,ok,?_⟩
  intro xs
  obtain ⟨u,other,rest⟩ := h (a::xs)
  have e := det _ _ _ _ _ ok other
  exact e.symm ▸ rest

end PolicyRefinement

-- Without NextUnique, a run-by-run witness can anticipate the next input.
namespace PolicyRefinement.Lookahead
def guess : Policy (Option Bool) Bool Unit := fun s a _ t =>
  match s with
  | none => ∃ b, t = some b
  | some b => a = b ∧ t = none
def echoUnit : Machine Unit Bool Unit := fun _ _ => ((), ())

theorem everyTrace (xs : List Bool) :
    Permitted guess none xs (observe echoUnit () xs) := by
  match xs with
  | [] => exact True.intro
  | [_] => exact ⟨some false,⟨false,rfl⟩,True.intro⟩
  | _::a::rest => exact ⟨some a,⟨a,rfl⟩,none,⟨rfl,rfl⟩,everyTrace rest⟩

theorem noSimulation (r : Option Bool → Unit → Prop) (init : r none ()) :
    ¬ Simulation guess echoUnit r := by
  intro sim
  obtain ⟨s,first,h⟩ := sim none () init false
  obtain ⟨b,rfl⟩ := first
  obtain ⟨_,next,_⟩ := sim (some b) () h (!b)
  have e : (!b) = b := next.1
  cases b <;> contradiction
end PolicyRefinement.Lookahead
