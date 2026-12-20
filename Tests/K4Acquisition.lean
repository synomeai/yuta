import Tests.K4Reuse
import research.Acquisition

namespace Yuta.K2.Tests.Acquisition
open Conv Conv.Acquisition Conv.ReuseBoundary Resources Mixed K1

-- F : onceTy -> onceTy, callable many times. The final argument is typed.
def F : Term 0 := .pi .many .linear onceTy (wk onceTy)
def result : Term 0 := .lam .many .linear onceTy (.var 0)
example : Delivered F result rid :=
  ⟨⟨_,_,_,_,rfl⟩,F,.bind true (.var 0),.refl _,checkSound (fuel := 8) rfl,rfl⟩

def producer : Term 0 := .pi .once .linear onceTy (wk F)
def cont : Term 0 := .pi .once .reuse F (wk onceTy)
def provider : Term 0 := .pi .once .linear cont (wk onceTy)
def directCtx := Ctx.bind .nil .linear producer
def cpsCtx := Ctx.bind .nil .linear provider

def uses : Nat → Term 1
  | 0 => wk idOnce
  | n+1 => .app (.var 0) (uses n)
def consumer (n : Nat) : Term 0 := .lam .once .reuse F (uses n)
def get : Term 1 := .app (.var 0) (wk idOnce)
def direct (n : Nat) : Term 1 := .app (wk (consumer n)) get
def cps (n : Nat) : Term 1 := .app (.var 0) (wk (consumer n))

-- The trivial adapter (λk. k (get)) still scales the original request.
def adapter : Term 1 := .lam .once .linear (wk cont) (.app (.var 0) (wk get))
#guard Conv.infer 8 directCtx adapter == some (wk provider)
#guard (Conv.check 8 directCtx adapter).isNone
#guard (Conv.check 8 directCtx get).isSome
#guard (Conv.check 8 (receive F) (uses 2)).isSome
#guard (Conv.check 8 (receive onceTy) (.var 0)).isNone

-- A linear variable is already a value in an open context, but its
-- unrestricted type does not make its demand repeatable.
def linearF := Ctx.bind .nil .linear F
example : Share (wk F) ∧ ¬ Fits (modes linearF) .reuse (basis 0) := by
  refine ⟨⟨_,.refl,rfl⟩,fun h => ?_⟩
  have z := noCapture (liveIff.mp h) 0 (.inl rfl)
  have e := congrArg (fun d : D => d.get 0) z
  simp [basis] at e

def identity1 := rid.rename Fin.succ
def bodyCode : Nat → Code 1
  | 0 => identity1
  | n+1 => .app (.var 0) (bodyCode n)
def naive (n : Nat) : Code 1 :=
  .app (.lam ((bodyCode n).rename (up Fin.succ))) (.app (.var 0) identity1)
def callback (n : Nat) : Code 1 :=
  .app (.var 0) (.lam ((bodyCode n).rename (up Fin.succ)))

-- Naive uses the compiler output of two checked parts, never an accepted
-- whole program. CPS is compiled as a whole in the provider context.
#guard [0,1,2,4].all fun n =>
  (Conv.infer 8 directCtx (direct n)).isSome &&
  (Conv.check 8 directCtx (direct n)).isNone &&
  Conv.compile 8 (receive F) (uses n) == some (bodyCode n) &&
  Conv.compile 8 directCtx get == some (Code.app (.var 0) identity1 : Code 1) &&
  Conv.compile 8 cpsCtx (cps n) == some (callback n) &&
  observe .direct identity1 32 (naive n) == some (n,identity1) &&
  observe .callback identity1 32 (callback n) == some (1,identity1) &&
  strictRequest identity1 identity1 (bodyCode n) 32 == some (1,identity1)

-- Neither syntactic once nor an unforced lambda entails an event now.
def delayed : Term 1 := .lam .once .linear (wk onceTy) (.app (wk get) (.var 0))
#guard (Conv.compile 8 directCtx delayed).isSome
#guard ((Conv.compile 8 directCtx delayed).bind (observe .direct identity1 32)).map Prod.fst == some 0
#guard ((Conv.compile 8 directCtx (.app delayed (wk idOnce))).bind
    (observe .direct identity1 32)) == some (1,identity1)

end Yuta.K2.Tests.Acquisition
