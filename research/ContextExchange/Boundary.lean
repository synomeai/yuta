import research.ContextExchange.Local

namespace Yuta.ContextExchange
open Closure
variable {S : Schema} {M N : Model S} {V : S.I → Type} {a : Env M V} {b : Env N V}

/-- Recover the greatest-relation method for nullary and unary operations.
In particular any family of safe candidates has a safe nonempty union. -/
theorem unary (arity : ∀ {k} {d : Fin k → S.I} {i}, S.Op d i → k ≤ 1)
    (existsSafe : Compatible M N a b) :
    ∃ P, Closed (Layer M N a b) P ∧ (∀ p, P p → Agree M N p) ∧
      ∀ Q, Closed (Layer M N a b) Q → (∀ p, Q p → Agree M N p) → ∀ p, Q p → P p := by
  let Good := fun Q => Closed (Layer M N a b) Q ∧ ∀ p, Q p → Agree M N p
  let U := fun p => ∃ Q, Good Q ∧ Q p
  obtain ⟨P,c,v⟩ := existsSafe
  refine ⟨U,?_,?_,fun Q k e p t => ⟨Q,⟨k,e⟩,t⟩⟩
  · intro q r
    cases r with
    | input x => exact ⟨P,⟨c,v⟩,c (.input x)⟩
    | @call k d i o x y h =>
      have small := arity o
      by_cases z : k = 0
      · exact ⟨P,⟨c,v⟩,c (.call o x y (fun j => False.elim (by have := j.isLt; omega)))⟩
      · let l : Fin k := ⟨0,by omega⟩
        obtain ⟨Q,g,p⟩ := h l
        refine ⟨Q,g,g.1 (.call o x y ?_)⟩
        intro j
        have eq : j = l := by omega
        rw [eq]
        exact p
  · rintro p ⟨Q,g,h⟩
    exact g.2 p h

/-- Comparing any bounded number of live names at once can still fail to
supply one uniform migration. The observer tests the order of two names. -/
theorem infinite :
    (∀ n, ∃ f : Nat → Nat, ∀ x y, x ≤ n → y ≤ n → (x < y ↔ f x > f y)) ∧
    ¬ ∃ f : Nat → Nat, ∀ x y, x < y ↔ f x > f y := by
  constructor
  · intro n
    exact ⟨fun x => n-x,by intros; dsimp only; omega⟩
  · rintro ⟨f,h⟩
    have bound (n) : f n + n ≤ f 0 := by
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih =>
        have dec := (h n (n+1)).mp (Nat.lt_succ_self n)
        omega
    have impossible := bound (f 0 + 1)
    omega

end Yuta.ContextExchange
