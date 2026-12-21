import research.T7Algebra
import Tests.K81

namespace Research.T7A.Tests
open Yuta.K7 K70.Borrow
-- A reusable operation takes a one-shot continuation linearly.
-- The client closes over a linear or erased ticket, not the provider.
def result (m : Yuta.Mixed.Mode) : Term n := .sigma m .linear key key
def resume (m : Yuta.Mixed.Mode) (k : Calls) : Term n := .pi k .linear key (result m)
def supply (m : Yuta.Mixed.Mode) (k : Calls) : Term n :=
  .lam .many .linear (resume m k) (.lam .once .linear key (.app (.var 1) (.var 0)))
def call (m : Yuta.Mixed.Mode) (k : Calls) : Term 2 :=
  .app (.app (supply m k)
    (.lam k .linear key (.pack (result m) (.var 2) (.var 0)))) (.var 0)
def scope (m : Yuta.Mixed.Mode) := Ctx.bind (.bind .nil m key) .linear key
example : (check 24 (scope .linear) (call .linear .once)).isSome = true := by decide +kernel
example : (check 24 (scope .linear) (call .linear .many)).isSome = false := by decide +kernel
example : (check 24 (scope .erased) (call .erased .once)).isSome = true := by decide +kernel
example : (check 24 (scope .erased) (call .erased .many)).isSome = false := by decide +kernel
theorem live (a b : Nat) :
    (compile 24 (scope .linear) (call .linear .once)).bind (run 24 [.atom b,.atom a]) =
      some (.pair (some (.atom a)) (some (.atom b))) := rfl
theorem ghost (b : Nat) :
    (compile 24 (scope .erased) (call .erased .once)).bind (run 24 [.atom b]) =
      some (.pair none (some (.atom b))) := rfl

open K81 K81.Ticket K81.Tests
theorem translated (n a : Nat) (allow : Nat → Bool) :
    (execute (lowerP (T7A.translate (Ticket.translate fresh)) (quoteP (retry n (n+1))))
      (machine Receipt allow a) ()).map observe = K76.run (upper Receipt allow) (retry n (n+1)) () := by
  rw [bridge,simulate]
  exact Ticket.simulate standard _ _ _ (validRetry n)
example : eval counter (fun n => 3+n) 5 0 none = some [3,4,5,6] := rfl
example : eval counter (fun n => 3+n) 4 0 none = none := rfl
end Research.T7A.Tests
