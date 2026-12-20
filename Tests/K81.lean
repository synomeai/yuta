import research.K81Ticket

namespace Research.K81.Tests
open K76 Ticket Yuta.K7
open OpenBoundary (wpOf)

-- This result type depends on the public exit index.
inductive Receipt : Public → Type where
  | accepted : Receipt .spent
  | returned (n : Nat) : Receipt (.held n)

def last (n : Nat) : (r : Bool) → Comp high Receipt (exit n r)
  | true => .ret .accepted
  | false => .ret (.returned (n+1))

def attempt (n ref : Nat) : Comp high Receipt (.held n) :=
  .ask (.submit n ref) (last n)
def retry (n next : Nat) : Comp high Receipt (.held n) :=
  .ask (.submit n n) (fun r => match (show Bool from r) with
    | true => .ret .accepted
    | false => attempt (n+1) next)

theorem validRetry (n : Nat) :
    wpOf d (fun _ _ _ => True) (retry n (n+1)) () := by
  refine ⟨rfl,fun r => ?_⟩
  change Bool at r
  cases r with
  | true => trivial
  | false => refine ⟨rfl,?_⟩; intro b; change Bool at b; cases b <;> trivial

theorem auditRetry (n : Nat) : audit (lower (translate fresh) (retry n (n+1))) = true :=
  link _ (validRetry n)
example (n : Nat) : audit (lower (translate fresh) (retry n n)) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have old : n = n+1 := (((reflect _).mp yes).2 false).1
  omega

-- An illegal attempt can be dormant when the first operation succeeds.
def live (n next : Nat) (policy : Nat → Bool) :=
  K76.run (machine Receipt policy 7) (lower (translate fresh) (retry n next)) ()
example : live 0 0 (fun _ => true) =
    some ([none,some true],⟨.spent,.accepted⟩) := rfl
example : live 0 0 (fun _ => false) = none := rfl
example : audit (lower (translate fresh) (retry 0 0)) = false := rfl

-- The same payload returns with a distinct binder after each refusal.
example : live 0 1 (fun _ => false) =
    some ([none,some false,none,some false],⟨.held 2,.returned 2⟩) := rfl
example : live 0 1 (fun n => decide (n = 1)) =
    some ([none,some false,none,some true],⟨.spent,.accepted⟩) := rfl
example (n address : Nat) (policy : Nat → Bool) :
    ∃ z, K76.run (machine Receipt policy address) (lower (translate fresh) (retry n (n+1))) () =
      some z ∧ K76.run (upper Receipt policy) (retry n (n+1)) () = some (observe z) :=
  endToEnd _ policy address (auditRetry n)

-- The dependency is enforced before erasure. The old name is in the
-- type context but the actual witness is for the current name.
example : (infer ctx (send 3)).isNone := rfl
example : (compile 20 ctx (send 3)).isNone := rfl
example : inspect 1 ⟨1,send 3,actual⟩ = false := rfl
example : inspect 1 (fresh 0) = false := rfl
example : compile 20 ctx (fresh 1).term = compile 20 ctx (fresh 0).term := rfl
example : inspect 1 (fresh 1) = true := rfl

def zero (n : Nat) : Arg := { fresh n with report := K80.nilD }
def hideProof (n : Nat) : Arg :=
  { fresh n with report := fun i => if i = 0 then 0 else actual i }
def leakProof (n : Nat) : Arg :=
  { fresh n with report := fun i => if i = 0 then 1 else actual i }
example : inspect 0 (zero 0) = false := rfl
example : inspect 0 (hideProof 0) = false := rfl
example : inspect 0 (leakProof 0) = false := rfl
example : runArg (zero 0) 7 = runArg (fresh 0) 7 := rfl
example : ¬ Implements related d e (translate zero) := by
  intro h
  have bad : false = true := (opExact _).mp h 0
  contradiction
example : audit (lower (translate hideProof) (retry 0 1)) = false := rfl
example : audit (lower (translate leakProof) (retry 0 1)) = false := rfl

-- Codomain alone cannot certify a dishonest translator rewriting a
-- bad reference to the current one. The op proof is mandatory.
def rewriteAll (_ : Nat) := fresh 0
example : audit (lower (translate rewriteAll) (attempt 0 99)) = true := rfl
example : audit (lower (translate fresh) (attempt 0 99)) = false := rfl
example : ¬ Implements related d e (translate rewriteAll) := by
  intro h
  have bad : false = true := (opExact _).mp h 1
  contradiction

-- A lower implementation cannot send a second time while pending,
-- nor issue another command once successful.
example (c : Micro (.pending n)) : c = .settle n := by cases c; rfl
example (c : Micro (.boundary .spent)) : False := by cases c
end Research.K81.Tests

namespace Research.K81.Tests
open K76 Ticket Yuta.K7

-- A second implementation uses a linear identity call to pass the payload.
def wrap (t : Term 6) : Term 6 := .app (.lam .once .linear (.var 2) (.var 0)) t
def changed (n : Nat) : Arg :=
  ⟨n,.pack (bundle 2) (wrap (.var 1)) (.var 0),actual⟩
theorem changedOK : Realizes changed := by
  constructor
  · apply (opExact _).mpr
    intro n
    unfold inspect
    simp only [changed,decide_true,Bool.true_and]
    rfl
  · intro n a
    change decide (a = a) = true
    exact decide_eq_true rfl

-- Arbitrary clients and schedules, with both concrete K7 implementations.
theorem exchange {V : Public → Type} (p : Comp high V i) (allow : Nat → Bool)
    (addr : Nat) (ok : OpenBoundary.wpOf d (fun _ _ _ => True) p ()) :
    (K76.run (machine V allow addr) (lower (translate changed) p) ()).map observe =
    (K76.run (machine V allow addr) (lower (translate fresh) p) ()).map observe :=
  (simulate changedOK p allow addr ok).trans (simulate standard p allow addr ok).symm

-- Running out of VM fuel is neither an ordinary refusal nor a usage error.
def deep (n : Nat) : Arg := ⟨n,.pack (bundle 2)
    (Nat.repeat wrap 12 (.var 1)) (.var 0),actual⟩
example : inspect 0 (deep 0) = true := rfl
example : runArg (deep 0) 7 = none := rfl
example : ¬ Realizes deep := by
  intro h
  have bad : false = true := h.payload 0 7
  contradiction
end Research.K81.Tests
