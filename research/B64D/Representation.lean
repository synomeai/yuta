import Std

/- Deterministic, total transitions. Only observations are public. -/
namespace B64D

structure Machine (S I O : Type) where
  start : S
  step : S → I → S
  view : S → O

variable {S M T I O A : Type}
namespace Machine
def run (p : Machine S I O) (s : S) (xs : List I) := xs.foldl p.step s

def trace (p : Machine S I O) (s : S) : List I → List O
  | [] => [p.view s]
  | i::is => p.view s :: p.trace (p.step s i) is

def observe (p : Machine S I O) (xs : List I) := p.view (p.run p.start xs)
end Machine

-- A dependent pair selects the private invariant and its three obligations.
structure Laws (p : Machine S I O) (q : Machine M I O) (R : S → M → Prop) : Prop where
  init : R p.start q.start
  keep : ∀ {s m}, R s m → ∀ i, R (p.step s i) (q.step m i)
  see : ∀ {s m}, R s m → p.view s = q.view m

abbrev Representation (p : Machine S I O) (q : Machine M I O) :=
  {R : S → M → Prop // Laws p q R}

variable {p : Machine S I O} {q : Machine M I O} {r : Machine T I O}
  {R : S → M → Prop} {s : S} {m : M}

theorem Laws.history (h : Laws p q R) (rel : R s m) (xs : List I) :
    R (p.run s xs) (q.run m xs) ∧ p.trace s xs = q.trace m xs := by
  induction xs generalizing s m with
  | nil => exact ⟨rel, congrArg (fun o => [o]) (h.see rel)⟩
  | cons i xs ih =>
    obtain ⟨next,out⟩ := ih (h.keep rel i)
    exact ⟨next,by rw [Machine.trace, Machine.trace, h.see rel, out]⟩

-- A private intermediate representation need not appear in the public contract.
theorem Laws.compose {U : M → T → Prop} (a : Laws p q R) (b : Laws q r U) :
    Laws p r (fun x z => ∃ y, R x y ∧ U y z) where
  init := ⟨_,a.init,b.init⟩
  keep := by
    rintro x z ⟨y,h,k⟩ i
    exact ⟨q.step y i,a.keep h i,b.keep k i⟩
  see := by
    rintro x z ⟨y,h,k⟩
    exact (a.see h).trans (b.see k)

-- A canonical relation pairs states reached by the same input history.
def reached (p : Machine S I O) (q : Machine M I O) (s : S) (m : M) : Prop :=
  ∃ xs, p.run p.start xs = s ∧ q.run q.start xs = m

theorem exactCriterion (p : Machine S I O) (q : Machine M I O) :
    Nonempty (Representation p q) ↔ ∀ xs, p.observe xs = q.observe xs := by
  constructor
  · rintro ⟨⟨_,h⟩⟩ xs
    exact h.see (h.history h.init xs).1
  intro eq
  refine ⟨⟨reached p q,⟨⟨[],rfl,rfl⟩,?_,?_⟩⟩⟩
  · rintro _ _ ⟨xs,rfl,rfl⟩ i
    exact ⟨xs ++ [i],by simp [Machine.run],by simp [Machine.run]⟩
  · rintro _ _ ⟨xs,rfl,rfl⟩
    exact eq xs

-- Replacement may also start mid-run, provided the two states represent
-- the same abstract state. Constructing a physical migration is separate.
theorem exchange {U : T → M → Prop} (a : Laws p q R) (b : Laws r q U)
    {t : T} (l : R s m) (u : U t m) (xs : List I) :
    p.trace s xs = r.trace t xs :=
  (a.history l xs).2.trans (b.history u xs).2.symm

-- A finite adaptive client may base its next request on each observation.
inductive Client (I O A : Type) where
  | stop (result : O → A)
  | ask (input : I) (next : O → Client I O A)

def Client.eval (p : Machine S I O) (s : S) : Client I O A → A
  | .stop f => f (p.view s)
  | .ask i k => Client.eval p (p.step s i) (k (p.view (p.step s i)))

theorem Laws.client (h : Laws p q R) (rel : R s m) (c : Client I O A) :
    c.eval p s = c.eval q m := by
  induction c generalizing s m with
  | stop f => exact congrArg f (h.see rel)
  | ask i k ih =>
    rw [Client.eval,Client.eval,h.see (h.keep rel i)]
    exact ih _ (h.keep rel i)

-- The client proof mentions only the public machine.
theorem reuse (cert : Representation p q) (c : Client I O A) (P : A → Prop)
    (ok : P (c.eval q q.start)) : P (c.eval p p.start) := by
  rw [cert.property.client cert.property.init]
  exact ok

-- Ownership accounting includes everything already returned to the caller.
def incoming (supply : I → List A) (xs : List I) := xs.flatMap supply

theorem resources (h : Laws p q R) (owned : S → List A) (stock : M → List A)
    (supply : I → List A) (bridge : ∀ s m, R s m → (owned s).Perm (stock m))
    (pay : ∀ m i, (stock (q.step m i)).Perm (stock m ++ supply i))
    (rel : R s m) (xs : List I) :
    (owned (p.run s xs)).Perm (owned s ++ incoming supply xs) := by
  induction xs generalizing s m with
  | nil => simp [Machine.run,incoming]
  | cons i xs ih =>
    have one := (bridge _ _ (h.keep rel i)).trans
      ((pay m i).trans ((bridge s m rel).symm.append_right _))
    have more := (ih (h.keep rel i)).trans (one.append_right _)
    simpa [Machine.run,incoming] using more


theorem uniqueTokens {p : Machine S I O} {q : Machine M I O} {R : S → M → Prop}
    (h : Laws p q R) (owned : S → List A) (stock : M → List A)
    (supply : I → List A) (bridge : ∀ s m, R s m → (owned s).Perm (stock m))
    (pay : ∀ m i, (stock (q.step m i)).Perm (stock m ++ supply i))
    (xs : List I) (fresh : (owned p.start ++ incoming supply xs).Nodup) :
    (owned (p.run p.start xs)).Nodup :=
  (resources h owned stock supply bridge pay h.init xs).nodup_iff.mpr fresh

namespace Limits

-- Dropping init admits the empty relation for every pair of machines.
theorem vacuous (p : Machine S I O) (q : Machine M I O) :
    (∀ (_ : S) (_ : M), False → ∀ _ : I, False) ∧
    (∀ s m, False → p.view s = q.view m) ∧
    ¬ Laws p q (fun _ _ => False) :=
  ⟨fun _ _ f => f.elim,fun _ _ f => f.elim,fun h => h.init⟩

-- Without an observation obligation, True always passes init and step.
theorem trivialInvariant (p : Machine S I O) (q : Machine M I O) :
    let R : S → M → Prop := fun _ _ => True
    R p.start q.start ∧ ∀ s m, R s m → ∀ i, R (p.step s i) (q.step m i) :=
  ⟨trivial,fun _ _ _ _ => trivial⟩

-- Sharing a nondeterministic permission does not force the same choice.
def constant (b : Bool) : Machine Bool Unit Bool := ⟨b,fun s _ => s,id⟩

theorem choice :
    (∀ xs, (constant true).observe xs ∈ [true,false]) ∧
    (∀ xs, (constant false).observe xs ∈ [true,false]) ∧
    ¬ Nonempty (Representation (constant true) (constant false)) := by
  refine ⟨fun xs => ?_,fun xs => ?_,fun h => ?_⟩
  · cases (constant true).observe xs <;> simp
  · cases (constant false).observe xs <;> simp
  · have bad : true = false := (exactCriterion _ _).mp h []
    contradiction

-- Equal public outputs alone do not imply resource conservation.
def leak : Machine Nat Unit Unit := ⟨0,fun n _ => n + 1,fun _ => ()⟩
def idle : Machine Nat Unit Unit := ⟨0,fun n _ => n,fun _ => ()⟩

theorem invisibleLeak : Nonempty (Representation leak idle) ∧
    leak.run leak.start [()] ≠ idle.run idle.start [()] := by
  exact ⟨(exactCriterion _ _).mpr (fun _ => rfl),by decide⟩

-- Distinct tokens may have identical payloads.
example : ([0,1] : List Nat).map (fun _ => 7) = [0,0].map (fun _ => 7) ∧
    ¬ ([0,1] : List Nat).Perm [0,0] := by
  refine ⟨rfl,fun p => ?_⟩
  have h : 1 = 0 := p.count_eq 1
  contradiction

end Limits
end B64D
