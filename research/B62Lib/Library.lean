import research.B62.State

namespace SequenceStudy
open B62
variable {C R S : Type}

-- Keep the *tag* of a converted reply, never both its payload and the new commands.
inductive Event (R : Type) where
  | observed (r : R)
  | handled (tag : Nat)

def weight (release : R → Nat) : Event R → Nat
  | .observed r => release r
  | .handled _ => 0

abbrev Policy (R C : Type) := R → Option (Nat × List C)

-- One layer of response expansion, exactly as in on. Synthesized commands
-- use the base handler; they cannot recursively invoke the policy.
def expand (step : S → C → S × R) (policy : Policy R C) (s : S) (c : C) :
    S × List (Event R) :=
  let (t,r) := step s c
  match policy r with
  | none => (t,[.observed r])
  | some (tag,cs) =>
    let (u,rs) := batch step t cs
    (u,.handled tag :: rs.map Event.observed)

def run (f : S → C → S × List (Event R)) (s : S) : List C → S × List (Event R)
  | [] => (s,[])
  | c::cs =>
    let (t,a) := f s c
    let (u,b) := run f t cs
    (u,a ++ b)

def emit (f : S → C → S × List (Event R)) (c : C)
    (q : S × List (Event R)) :=
  let (t,rs) := f q.1 c
  (t,rs.reverse ++ q.2)

-- Program encoded by the ordinary higher-order fold in Fold.yuta.
def interpret (xs : List C) (X : Type) (op : C → X → X) (z : X) : X :=
  xs.foldl (fun x c => op c x) z

theorem append (xs : List C) (c : C) (X : Type) (op : C → X → X) (z : X) :
    interpret (xs ++ [c]) X op z = op c (interpret xs X op z) := by
  simp [interpret,List.foldl_append]

theorem foldEq (f : S → C → S × List (Event R)) (s : S) (xs : List C)
    (h : List (Event R)) :
    interpret xs _ (emit f) (s,h) = ((run f s xs).1,(run f s xs).2.reverse ++ h) := by
  induction xs generalizing s h with
  | nil => rfl
  | cons c cs ih =>
    simpa [interpret,emit,run,List.append_assoc] using
      ih (f s c).1 ((f s c).2.reverse ++ h)

theorem converted (release : R → Nat) (rs : List R) :
    mass (weight release) (rs.map Event.observed) = mass release rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [mass,weight] at ih ⊢; exact ih

-- The static once-only routing rule discharges the policy premise when
-- each transferred field has the same weight before and after transfer.
theorem conserve (step : S → C → S × R) (policy : Policy R C)
    (stock : S → Nat) (give : C → Nat) (release : R → Nat)
    (localLaw : ∀ s c, stock s + give c = stock (step s c).1 + release (step s c).2)
    (handoff : ∀ r tag ys, policy r = some (tag,ys) → release r = mass give ys)
    (s : S) (xs : List C) :
    stock s + mass give xs =
      stock (run (expand step policy) s xs).1 +
      mass (weight release) (run (expand step policy) s xs).2 := by
  have one : ∀ s c, stock s + give c = stock (expand step policy s c).1 +
      mass (weight release) (expand step policy s c).2 := by
    intro q c
    rw [localLaw]
    simp only [expand]
    cases e : policy (step q c).2 with
    | none => simp [mass,weight]
    | some v =>
      obtain ⟨tag,ys⟩ := v
      rw [handoff _ _ _ e,account step stock give release localLaw]
      simp [mass,weight,Function.comp_def]
  induction xs generalizing s with
  | nil => simp [run,mass]
  | cons c cs ih =>
    have a := one s c
    have b := ih (expand step policy s c).1
    simp [run,mass] at a b ⊢
    omega

namespace Ring
open B62.Queue
variable {A : Type}

def retry : Policy (Reply A) (Op A)
  | .busy x => some (0,[.pop,.push x])
  | _ => none

theorem safe (cap : Nat) (w : A → Nat) (s : List A) (xs : List (Op A)) :
    mass w s + mass (give w) xs =
      mass w (run (expand (tick cap) retry) s xs).1 +
      mass (weight (out w)) (run (expand (tick cap) retry) s xs).2 := by
  apply conserve
  · intro q c
    simpa [batch,mass] using balance cap w q [c]
  · intro r tag ys e
    cases r <;> simp [retry] at e
    obtain ⟨rfl,rfl⟩ := e
    simp [mass,give,out]

example : ¬ (∀ x : Nat, out (fun _ => 1) (.busy x) =
    mass (give (fun _ => 1)) [.push x,.push x]) := by
  intro h
  have := h 0
  contradiction
end Ring
end SequenceStudy
