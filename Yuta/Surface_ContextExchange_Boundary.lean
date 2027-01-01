import Yuta.Surface_ContextExchange_Local

namespace Yuta.ContextExchange
open Closure
variable {S : Schema} {M N : Model S} {V : S.I → Type} {a : Env M V} {b : Env N V}

/-- The union always preserves observations. Closure is the remaining condition. -/
def safeUnion (a : Env M V) (b : Env N V) (p : Pairing M N) :=
  ∃ Q, Safe M N a b Q ∧ Q p

def HasLargest (a : Env M V) (b : Env N V) :=
  ∃ P, Safe M N a b P ∧ ∀ Q, Safe M N a b Q → ∀ p, Q p → P p

theorem largest_iff :
    HasLargest a b ↔ Closed (Layer M N a b) (safeUnion a b) := by
  constructor
  · rintro ⟨P,h,upper⟩ p step
    exact ⟨P,h,h.1 (positive M N a b (fun x ⟨Q,k,r⟩ => upper Q k x r) p step)⟩
  · intro closed
    exact ⟨_,⟨closed,fun p ⟨_,h,r⟩ => h.2 p r⟩,fun Q h _ r => ⟨Q,h,r⟩⟩

/-- A nullary operation needs any safe witness, a unary one needs just its
argument's witness. Neither case needs to combine different relations. -/
theorem unary (arity : ∀ {k} {d : Fin k → S.I} {i}, S.Op d i → k ≤ 1) :
    Compatible M N a b ↔ HasLargest a b := by
  refine ⟨?_,fun ⟨P,h,_⟩ => ⟨P,h⟩⟩
  rintro ⟨P,h⟩
  apply largest_iff.mpr
  intro q r
  cases r with
  | input x => exact ⟨P,h,h.1 (.input x)⟩
  | @call k _ _ o x y args =>
    cases k with
    | zero => exact ⟨P,h,h.1 (.call o x y (fun j => Fin.elim0 j))⟩
    | succ n =>
      have small := Nat.le_of_succ_le_succ (arity o)
      cases Nat.eq_zero_of_le_zero small
      let first : Fin 1 := ⟨0,Nat.zero_lt_succ 0⟩
      obtain ⟨Q,g,p⟩ := args first
      refine ⟨Q,g,g.1 (.call o x y ?_)⟩
      intro j
      rw [show j = first from Fin.ext j.val_eq_zero]
      exact p

/-- Comparing any bounded number of live names at once can still fail to
supply one uniform migration. The observer tests the order of two names. -/
theorem infinite :
    (∀ n, ∃ f : Nat → Nat, ∀ x y, x ≤ n → y ≤ n → (x < y ↔ f x > f y)) ∧
    ¬ ∃ f : Nat → Nat, ∀ x y, x < y ↔ f x > f y := by
  constructor
  · intro n
    exact ⟨fun x => n-x,by intros; dsimp only; omega⟩
  · rintro ⟨f,h⟩
    suffices bad : ∀ n, False from bad 0
    intro n
    induction n using (measure f).wf.induction with
    | h n ih => exact ih (n+1) ((h n (n+1)).mp (Nat.lt_succ_self n))

end Yuta.ContextExchange
