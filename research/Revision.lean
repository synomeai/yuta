import research.OpenProgram

/- B4.4a-f. Revisions are evaluated from declared inputs only. A consumer
   gets exactly the result exposed by each child, never its private state. -/
namespace Revision
variable {K V : Type}
abbrev Store (K V : Type) := K → Option V

-- A branch uses one declared key and may require both results. Shared
-- nodes are modelled by repeated subtrees. No cycles or implicit state.
inductive Expr (K V : Type) where
  | const (v : V)
  | read (k : K)
  | pair (f : V → V → Option V) (a b : Expr K V)

namespace Expr
def run (s : Store K V) : Expr K V → Option V
  | .const v => some v
  | .read k => s k
  | .pair f a b => do f (← a.run s) (← b.run s)

def deps : Expr K V → List K
  | .const _ => []
  | .read k => [k]
  | .pair _ a b => a.deps ++ b.deps

theorem localResult (a : Expr K V) (s t : Store K V)
    (same : ∀ k ∈ a.deps, s k = t k) : a.run s = a.run t := by
  induction a with
  | const => rfl
  | read k => exact same k (by simp [deps])
  | pair f a b ha hb =>
    simp only [deps, List.mem_append] at same
    simp only [run, ha (fun k h => same k (.inl h)), hb (fun k h => same k (.inr h))]

-- Cached old results require provenance. Reads of missing keys are tracked.
def refresh (s t : Store K V) (hit : Expr K V → Bool)
    (cache : Expr K V → Option V) : Expr K V → Option V
  | .const v => some v
  | .read k => t k
  | .pair f a b =>
    if hit (.pair f a b) then cache (.pair f a b)
    else do f (← refresh s t hit cache a) (← refresh s t hit cache b)

theorem refreshEq (s t : Store K V) (hit : Expr K V → Bool)
    (cache : Expr K V → Option V)
    (valid : ∀ e, hit e = true → cache e = e.run s)
    (stable : ∀ e, hit e = true → ∀ k ∈ e.deps, s k = t k)
    (e : Expr K V) : refresh s t hit cache e = e.run t := by
  induction e with
  | const => rfl
  | read => rfl
  | pair f a b ha hb =>
    rw [refresh]
    split
    · next h => exact (valid _ h).trans (localResult _ _ _ (stable _ h))
    · simp only [ha,hb,run]

theorem missing (e : Expr K V) (s : Store K V) (k : K)
    (uses : k ∈ e.deps) (gone : s k = none) : e.run s = none := by
  induction e with
  | const => simp [deps] at uses
  | read i =>
    simp [deps] at uses
    subst i; exact gone
  | pair f a b ha hb =>
    simp only [deps, List.mem_append] at uses
    rcases uses with h|h
    · simp [run, ha h]
    · cases h' : a.run s <;> simp [run,h',hb h]
end Expr

-- Root and later contributions can share a representation while retaining
-- their withdrawal rights. The payload alone does not determine them.
structure Part (V : Type) where
  body : V
  fixed : Bool

def withdraw (p : Part V) := if p.fixed then some p.body else none

theorem cannotForgetOrigin : ¬ ∃ f : Bool → Option Bool,
    ∀ p : Part Bool, f p.body = withdraw p := by
  rintro ⟨f,h⟩
  have e := (h ⟨false,true⟩).symm.trans (h ⟨false,false⟩)
  simp [withdraw] at e

-- For a fixed observer, the image of examples is the strongest predicate
-- true of them all. It does not establish the receiver's intent.
def image {X O : Type} (seen : X → Prop) (obs : X → O) (o : O) :=
  ∃ x, seen x ∧ obs x = o

theorem strongest {X O : Type} (seen : X → Prop) (obs : X → O) (P : O → Prop) :
    (∀ x, seen x → P (obs x)) ↔ ∀ o, image seen obs o → P o := by
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    exact h x hx
  · exact fun h x hx => h _ ⟨x,hx,rfl⟩

-- Retracting a choice generally moves against the partial reconstruction.
-- Model a change by two maps into a fixed receiver, not by asserting
-- that the new state always refines the old one.
open ToolchainContract
theorem noReverse : ¬ Nonempty (Step fixed both) := by
  rintro ⟨s⟩
  exact lostChoice (fun _ h => s.reflect h)
end Revision

-- The necessary and sufficient law for reusing an observer-only decision.
-- A user may also need adequacy of evidence or an actual migration.
namespace Revision
theorem exchangeIff {X O : Type} (obs : X → O) (client : X → Prop) :
    (∃ P : O → Prop, ∀ x, client x ↔ P (obs x)) ↔
    ∀ x y, obs x = obs y → (client x ↔ client y) :=
  OpenProgramReview.recoverIff obs client

-- Two opposite encodings satisfy their own right inverse.
-- Observing round trips alone does not determine whether old bytes are read.
def codec (flip x : Bool) : Bool := xor flip x
def inverse (flip : Bool) : Bool := decide (∀ x, codec flip (codec flip x) = x)
def legacy (flip : Bool) := ∀ x, codec flip (codec false x) = x
theorem notEnough : ¬ ∃ P : Bool → Prop, ∀ x, legacy x ↔ P (inverse x) := by
  intro h
  have e := (exchangeIff inverse legacy).mp h false true (by decide)
  unfold legacy codec at e
  revert e
  decide
end Revision
