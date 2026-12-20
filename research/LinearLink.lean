import research.LinkedAllocation
import research.Composition

/-! K4.6e. Component substitution, simultaneous demands and sequential transfer. -/
namespace Research.LinearLink
open Yuta.K2 Yuta.K2.Conv Yuta.Mixed Yuta.K1 Ownership Linked

variable {m n : Nat} {Γ : Ctx m} {Δ : Ctx n} {t A : Term m}
  {d : Demand m} {p : Plan m} {σ : Sub m n} {M : Mat D n m} {P : Fin m → Plan n}

-- Transport includes typed images, their actual flows and capture safety.
-- Once those are established, the global budget is exact for this client.
theorem fitsExactly (src : Summary Γ t A d p) (ctx : Context Δ)
    (tr : Transport Γ Δ σ M P) :
    (∃ B q, Accepted Δ (sub σ t) B q) ↔ OK (modes Δ) (act M d) := by
  constructor
  · rintro ⟨_,_,acc⟩
    obtain ⟨v,f,ok⟩ := acc.use
    rwa [← (f.unique (src.flow.subst tr)).1]
  · intro ok
    obtain ⟨_,_,s⟩ := src.subst ctx tr ok
    exact ⟨_,_,summary_iff.mpr ⟨_,s⟩⟩

-- A law assignment and a resource transport are different inputs.
-- This checks a fixed client's demand, not all clients of the interface.
variable {X W I J O : Type} [DecidableEq I] [DecidableEq J] [DecidableEq O]
  {l k : Nat} {e : Composition.Env X W I J O} {s : Composition.Selection I J l}
  {proofs : Fin k → ContractSwap.Evidence e.ops} {route : Fin l → Fin k}

def combineChecks (env : Composition.Env X W I J O) (sites : Composition.Selection I J l)
    (pool : Fin k → ContractSwap.Evidence env.ops) (routes : Fin l → Fin k)
    (target : Ctx n) (mat : Mat D n m) (uses : Demand m) : Bool :=
  Composition.check env sites pool routes && decide (OK (modes target) (act mat uses))

theorem combinedExact (src : Summary Γ t A d p) (ctx : Context Δ)
    (tr : Transport Γ Δ σ M P) :
    combineChecks e s proofs route Δ M d = true ↔
      Composition.check e s proofs route = true ∧ ∃ B q, Accepted Δ (sub σ t) B q := by
  rw [fitsExactly src ctx tr]
  simp only [combineChecks,Bool.and_eq_true,decide_eq_true_eq]

-- Replacement only needs the same total demand for this client's usage.
-- This is neither a type compatibility test nor a behavior theorem.
theorem replace {τ : Sub m n} {N : Mat D n m} {Q : Fin m → Plan n}
    (src : Summary Γ t A d p) (ctx : Context Δ)
    (a : Transport Γ Δ σ M P) (b : Transport Γ Δ τ N Q)
    (same : act M d = act N d) :
    (∃ B q, Accepted Δ (sub σ t) B q) ↔ (∃ B q, Accepted Δ (sub τ t) B q) := by
  rw [fitsExactly src ctx a, fitsExactly src ctx b, same]

-- Even erased uses compete for a single logical ticket.
theorem splitOnce (x y : Q) : x + y = 1 ↔ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by
  cases x <;> cases y <;> decide

theorem exclusive {g : Env n} {u v : Demand n} (i : Fin n)
    (b : g i = .linear ∨ g i = .erased) (h : OK g (fun j => u j + v j)) :
    ((u i).get 0 = 1 ∧ (v i).get 0 = 0) ∨ ((u i).get 0 = 0 ∧ (v i).get 0 = 1) := by
  apply (splitOnce _ _).mp
  have e := Within.exact (q := u i + v i) (fun c => ⟨h.1 i c,h.2 i c⟩) b
  change (u i + v i).get 0 = 1
  rw [e]
  rcases b with l|l <;> rw [l] <;> rfl

-- Counted slots must also correspond to real, distinct entitlements.
theorem backedLink {packet : Packet n} {f : Rights} (h : Backed Δ packet f)
    (src : Summary Γ t A d p) (tr : Transport Γ Δ σ M P)
    (acc : ∃ B q, Accepted Δ (sub σ t) B q) :
    ∀ addr gen, packet.localRights addr = some gen →
      ∃ i, packet.slots i = ⟨addr,gen⟩ ∧ act M d i = 1 ∧
        ∀ j, (packet.slots j).addr = addr → j = i := by
  obtain ⟨_,_,_,account⟩ := Linked.link h src tr ((fitsExactly src h.ctx tr).mp acc)
  exact account

-- After transfer the former owner cannot act on the ticket. Returning
-- that same right restores both maps, including all unrelated addresses.
theorem handoff {h : Heap} {a b : Rights} {p g : Nat}
    (v : Valid h a b) (owns : a p = some g) :
    let a' := put a p none
    let b' := put b p (some g)
    Valid h a' b' ∧ a' p = none ∧ b' p = some g ∧
      put b' p none = b ∧ put a' p (some g) = a := by
  refine ⟨transfer v owns,by simp [put],by simp [put],?_,?_⟩
  · funext i
    by_cases e : i = p
    · subst i; simp [put,(Join.exclusive v owns).1]
    · simp [put,e]
  · funext i
    by_cases e : i = p
    · subst i; simp [put,owns]
    · simp [put,e]

end Research.LinearLink
