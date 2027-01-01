import Yuta.Kernel_PolicyRefinement
import Yuta.Kernel_ProgramMachine
import Yuta.Kernel_NormalizationReplay

namespace Yuta.ProgramEvaluation.Certificate
open PolicyRefinement
variable {C A O : Type}

-- The finite state list is an untrusted over-approximation. It may omit
-- unreachable states. Operation coverage comes from the receiver.
def check [DecidableEq C] (f : Machine C A O) (start : C) (inv : C → Prop)
    [DecidablePred inv] (states : List C) (actions : List A) : Bool :=
  decide (start ∈ states) && states.all fun c =>
    decide (inv c) && actions.all fun a => decide ((f c a).2 ∈ states)

variable {f : Machine C A O} {start : C} {inv : C → Prop}
  {states : List C} {actions : List A}

-- This variant also handles infinitely many actions if the caller proves
-- that each successor is represented by the finite action set.
theorem soundBy [DecidableEq C] [DecidablePred inv]
    (cover : ∀ c ∈ states, ∀ a, ∃ b ∈ actions, (f c a).2 = (f c b).2)
    (h : check f start inv states actions = true) :
    ∀ c, Reach f start c → inv c := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  intro c reach
  have mem : c ∈ states := by
    induction reach with
    | init => exact h.1
    | @step x _ a ih =>
      obtain ⟨b,mem,eq⟩ := cover x ih a
      rw [eq]; exact (h.2 x ih).2 b mem
  exact (h.2 c mem).1

theorem sound [DecidableEq C] [DecidablePred inv]
    (cover : ∀ a, a ∈ actions)
    (h : check f start inv states actions = true) :
    ∀ c, Reach f start c → inv c :=
  soundBy (fun _ _ a => ⟨a,cover a,rfl⟩) h

-- Only the checked API returns proof objects. An incomplete enumeration
-- cannot be silently promoted from a successful finite test.
def certify [DecidableEq C] (f : Machine C A O) (start : C) (inv : C → Prop)
    [DecidablePred inv] (states : List C) (actions : List A)
    (cover : ∀ a, a ∈ actions) : Option (PLift (∀ c, Reach f start c → inv c)) :=
  if h : check f start inv states actions then some ⟨sound cover h⟩ else none

-- The certificate gives a simulation by the claimed abstraction, hence
-- the policy allows every finite history.
theorem simulates {S : Type} {p : Policy S A O} {view : C → S}
    [DecidableEq C] [DecidablePred inv]
    (cover : ∀ c ∈ states, ∀ a, ∃ b ∈ actions, (f c a).2 = (f c b).2)
    (h : check f start inv states actions = true)
    (step : ∀ c, inv c → Preserves p f view c) :
    Sim (graph f) p Eq Eq (Tracked f start view) ∧ Incl (graph f) start p (view start) :=
  have sim := (viewSim p f view start).mp fun c r => step c (soundBy cover h c r)
  ⟨sim,sim.included ⟨.init,rfl⟩⟩

-- Two implementations with different private states, each checked against
-- one specification on its own finite certificate, are observed alike.
theorem exchange {D S : Type} [DecidableEq C] [DecidableEq D] {p : Policy S A O}
    {g : Machine D A O} {v : C → S} {w : D → S} {d : D}
    (det : Determined p (v start)) (same : v start = w d)
    [DecidablePred inv] {J : D → Prop} [DecidablePred J] {ds : List D} {bs : List A}
    (left : check f start inv states actions = true) (right : check g d J ds bs = true)
    (lc : ∀ x ∈ states, ∀ a, ∃ b ∈ actions, (f x a).2 = (f x b).2)
    (rc : ∀ x ∈ ds, ∀ a, ∃ b ∈ bs, (g x a).2 = (g x b).2)
    (lp : ∀ x, inv x → Preserves p f v x) (rp : ∀ x, J x → Preserves p g w x) :
    Same f g start d :=
  (machines f g start d).mp <| PolicyRefinement.exchange
    (simulates lc left lp).2 (same ▸ (simulates rc right rp).2)
    det (graphAnswers g d)

def replay (f : Machine C A O) (start : C) (xs : List A) : C :=
  xs.foldl (fun c a => (f c a).2) start

theorem reachable (f : Machine C A O) (start : C) (xs : List A) :
    Reach f start (replay f start xs) := by
  suffices ∀ c, Reach f start c → Reach f start (replay f c xs) from this start .init
  induction xs with
  | nil => exact fun _ h => h
  | cons a _ ih => exact fun c h => ih _ (.step h a)

def counter [DecidableEq C] (f : Machine C A O) (start : C) (inv : C → Prop)
    [DecidablePred inv] (xs : List A) (alleged : C) : Bool :=
  decide (replay f start xs = alleged ∧ ¬inv alleged)

theorem counterSound [DecidableEq C] [DecidablePred inv] {xs alleged}
    (h : counter f start inv xs alleged = true) :
    Reach f start alleged ∧ ¬inv alleged := by
  obtain ⟨eq,bad⟩ := of_decide_eq_true h
  exact ⟨eq ▸ reachable f start xs,bad⟩

theorem counterExact [DecidableEq C] [DecidablePred inv] (c : C) :
    (∃ xs, counter f start inv xs c = true) ↔ Reach f start c ∧ ¬inv c := by
  refine ⟨fun ⟨_,h⟩ => counterSound h,?_⟩
  rintro ⟨r,bad⟩
  have path : ∃ xs, replay f start xs = c := by
    clear bad
    induction r with
    | init => exact ⟨[],rfl⟩
    | step _ a ih =>
      obtain ⟨xs,rfl⟩ := ih
      exact ⟨xs ++ [a],by simp [replay,List.foldl_append]⟩
  obtain ⟨xs,h⟩ := path
  exact ⟨xs,by simp [counter,h,bad]⟩

#print axioms soundBy
#print axioms simulates
#print axioms exchange
#print axioms counterExact

end Yuta.ProgramEvaluation.Certificate

namespace Yuta.ProgramEvaluation.Certificate.Example
open PolicyRefinement
open Yuta.Term

-- An actual checked case function. A failed compilation, malformed value
-- or VM error leads to the explicit fault state, never a fabricated bit.
def toggle : E Code := do
  let d ← declare {} "Flag" ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩
  let a := Expr.fam "Flag" []
  let m := Expr.lam .many .index a a
  let t := Expr.lam .many lin a (.elim "Flag" [[],[]] m
    [.intro "Flag" 1 [],.intro "Flag" 0 []] (.var 0))
  Request.check ⟨[],.pi .many lin a a⟩ d t
  compile d 16 t

def next (fuel : Nat) (c : Option Bool) : Option Bool := do
  let b ← c
  let code ← toggle.toOption
  match run code fuel (.node "Flag" b.toNat []) with
  | .ok (.node "Flag" 0 []) => some false
  | .ok (.node "Flag" 1 []) => some true
  | _ => none

def machine (fuel : Nat) : Machine (Option Bool) Bool Unit :=
  fun c a => ((),if a then next fuel c else c)

def states := [some false,some true]
def actions := [false,true]
def safe (c : Option Bool) := c ≠ none
instance : DecidablePred safe := fun c => inferInstanceAs (Decidable (c ≠ none))

#guard check (machine 16) (some false) safe states actions
#guard !check (machine 16) (some false) safe [some true] actions
#guard !check (machine 16) (some false) safe [some false] actions
#guard !check (machine 16) (some false) safe (none::states) actions
#guard !check (machine 0) (some false) safe states actions
#guard counter (machine 0) (some false) safe [false,true] none
#guard !counter (machine 0) (some false) safe [false] none
#guard !counter (machine 16) (some false) safe [true] (some true)
#guard counter (machine 16) (some false) (fun c => c = some false) [true] (some true)
#guard !counter (machine 16) (some false) (fun c => c = some false) [] (some true)

def allInputs : Option (PLift (∀ c, Reach (machine 16) (some false) c → safe c)) :=
  certify (machine 16) (some false) safe states actions (fun a => by cases a <;> simp [actions])

#guard allInputs.isSome
#print axioms sound
end Yuta.ProgramEvaluation.Certificate.Example
