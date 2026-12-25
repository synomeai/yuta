import research.Ownership
import Tests.Candidate
import Tests.Boundaries

namespace Tests.Ownership
open Yuta Yuta.Pilot Yuta.Pilot.Checker Yuta.Pilot.Examples Tests.Candidate

-- Own : Nat -> Prop is an opaque predicate. The index is never the authority.
def own : Code := .pi .unrestricted idx .nat (.sort .prop)
def atAddr (f p : Nat) := Code.app (.var f) (.var p)
def handle (f : Nat) := Code.sigma live ghost .nat (atAddr (f+1) 0)
def handles (f : Nat) := Code.sigma lin lin (handle f) (handle (f+1))
def mkHandle (f p : Nat) (h : Code) := Code.pair (handle f) (.var p) h
def client (body : Code) := Code.lam .unrestricted idx own (.lam .unrestricted live .nat body)

def clone := client (.lam .unrestricted ghost (atAddr 1 0)
  (.pair (handles 2) (mkHandle 2 1 (.var 0)) (mkHandle 2 1 (.var 0))))
def issuedTwice := client (.lam .unrestricted ghost (atAddr 1 0)
  (.lam .linear ghost (atAddr 2 1)
    (.pair (handles 3) (mkHandle 3 2 (.var 1)) (mkHandle 3 2 (.var 0)))))
#guard fails clone .usage
#guard (check 32 issuedTwice).isOk
#guard fails (client (mkHandle 1 0 (.var 0))) .mismatch
#guard fails (client (.lam .unrestricted ghost (atAddr 1 0) (.var 1))) .usage
#guard fails (client (.lam .unrestricted ghost (atAddr 1 0)
  (.lam .linear live .nat (mkHandle 3 0 (.var 1))))) .mismatch
#guard (check 32 (client (.lam .unrestricted ghost (atAddr 1 0)
  (.lam .linear live .nat (mkHandle 3 2 (.var 1)))))).isOk

-- An assumed unrestricted issuer can produce two fresh terms for the
-- same logical address. The client is valid only under that assumption.
def useIssuer (calls : Usage) (slot : Binder) : Code :=
  let make := mkHandle 2 1 (.app (.var 0) (.var 1))
  client (.lam .unrestricted slot (.pi calls idx .nat (atAddr 2 0))
    (.pair (handles 2) make make))
#guard (check 32 (useIssuer .unrestricted idx)).isOk
#guard fails (useIssuer .linear ghost) .usage
#guard fails (useIssuer .linear idx) .missingFact

-- Two different assumptions can authorize identical projected code.
def sameOutput : Bool :=
  match project 32 issuedTwice, project 32 (useIssuer .unrestricted idx) with
  | .ok (_,some a), .ok (_,some b) => a == b
  | _,_ => false
#guard sameOutput

-- Two abstract providers with identical signatures are independent.
-- The enclosing binders supply F, G, p, and h : F p.
def provider (family : Nat) : Code :=
  .lam .unrestricted idx own (.lam .unrestricted idx own
    (.lam .unrestricted live .nat (.lam .unrestricted ghost (atAddr 2 0)
      (mkHandle family 1 (.var 0)))))
#guard (check 32 (provider 3)).isOk
#guard fails (provider 2) .mismatch

-- An address with a generation tag. Even when the address agrees, the
-- second index must be the same one as in the proof.
def ownGen : Code := .pi .unrestricted idx .nat own
def atGen (f p gen : Nat) := Code.app (atAddr f p) (.var gen)
def tagged (gen : Nat) : Code :=
  .lam .unrestricted idx ownGen (.lam .unrestricted live .nat
    (.lam .unrestricted idx .nat (.lam .unrestricted idx .nat
      (.lam .unrestricted ghost (atGen 3 2 1)
        (.pair (.sigma live ghost .nat (atGen 5 0 (gen+1))) (.var 3) (.var 0))))))
#guard (check 32 (tagged 2)).isOk
#guard fails (tagged 1) .mismatch

-- The earlier M0-H10 fixture used a type family, not a proposition.
def typed (c : Code) : Code := match c with
  | .lam k _ _ e => .lam k dataArg family e
  | _ => c
example : raw (typed issuedTwice) = Tests.Boundaries.issuedTwice := rfl
example : raw (typed clone) = Tests.Boundaries.clone := rfl
#guard (check 32 (typed issuedTwice)).isOk
#guard fails (typed clone) .usage

-- Realizing the two incoming tickets as disjoint permissions is impossible.
-- This connects a concrete accepted interface to an explicit interpretation,
-- not a logical-relations theorem about arbitrary programs.
open Research.Ownership
theorem impossibleInputs (p : Addr) (g j : Gen) :
    (∃ ty, Accept [] (raw issuedTwice) ty) ∧
    ¬ ∃ r, Sep (Own p g) (Own p j) r := by
  constructor
  · exact ⟨(check 32 issuedTwice).toOption.getD (.sort .prop),
      check_sound (fuel := 32) (code := issuedTwice) (by rfl)⟩
  · intro s
    exact compatible.mp s rfl

-- Same address, two independent snapshots. Sequential allocation rejects
-- the second request. Releasing the cell permits a new generation.
def first := alloc empty noneHeld 7 42
#guard (first.bind fun (h,a) => alloc h a 7 8).isNone
#guard (first.bind fun (h,a) => (alloc (free h 7) (put a 7 none) 7 8).bind
  fun (_,b) => b 7) == some 1

-- Non-vacuous two-cell exchange with a third, untouched cell.
def sample (i : Nat) : Cell := ⟨i+1,some (10*i)⟩
#guard exchange sample 2 5 2 == ⟨3,some 50⟩
#guard exchange sample 2 5 5 == ⟨6,some 20⟩
#guard exchange sample 2 5 3 == sample 3

def mine : Rights := put (ticket 5 6) 2 (some 3)
def others : Rights := fun i => if i = 2 ∨ i = 5 then none else some (i+1)

theorem sampleValid : Valid sample mine others := by
  intro i
  by_cases x : i = 2
  · subst i; exact .inr ⟨rfl,rfl⟩
  by_cases y : i = 5
  · subst i; exact .inr ⟨rfl,rfl⟩
  exact .inl ⟨by simp [mine,put,ticket,noneHeld,x,y],
    by simp [others,x,y,active,sample]⟩

theorem samplePre : Sep (Own 2 3) (Own 5 6) mine := by
  refine ⟨ticket 2 3,ticket 5 6,?_,rfl,rfl⟩
  intro i
  by_cases x : i = 2
  · subst i; exact .inr ⟨rfl,rfl⟩
  exact .inl ⟨by simp [ticket,put,noneHeld,x], by simp [mine,put,x]⟩

example : Valid (exchange sample 2 5) mine others :=
  (swapSeparated sampleValid samplePre).1

-- After transfer the sender has lost its authorization at the given slot.
example : Valid sample (put mine 2 none) (put others 2 (some 3)) :=
  transfer sampleValid (p := 2) (g := 3) rfl

end Tests.Ownership
