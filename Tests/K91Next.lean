import research.K91AB
import research.K91CD
import research.K91E

namespace Research.K91Next
open Yuta.K7 Yuta.Mixed Yuta.K1 K91A K91B K91C K91D K91E K91
-- Two logical uses of the proof, but only one live value.
def twice : Term 4 :=
  .pack (.sigma .linear .erased box (.var 3)) forward (.var 0)
example : (check 20 ctx twice).isSome = false := by decide +kernel
example : (inferWith exactView ctx twice).isSome = true := by decide +kernel

def zero : Demand 1 := fun _ => 0
def onceD : Demand 1 := fun _ => 1
def choice := alt (exactD zero) (exactD onceD)
example : fits (fun _ => .reuse) choice := by unfold fits Below; decide +kernel
example : ¬fits owner choice := by unfold fits Below; decide +kernel
example : fits owner (alt (exactD onceD) (exactD onceD)) := by unfold fits Below; decide +kernel
example : ¬fits owner (seqB (exactD onceD) (exactD onceD)) := by unfold fits Below; decide +kernel
example : ¬fits (fun _ => .erased) (alt (exactD zero) (exactD (fun _ => hi .erased))) := by
  unfold fits Below; decide +kernel

def stream : VecT Nat 3 := cons 1 (cons 2 (cons 3 (nil Nat)))
example : walk Nat K91C.File (write (· != 2)) stream ⟨[],[]⟩ = ⟨[1],[2,3]⟩ := rfl
example : rev Nat stream = [3,2,1] := rfl
example : cost Nat stream = 3 := rfl

def candidate (b c : Mode) (cert : Bool) : K91D.Decl := ⟨[⟨b,cert⟩],true,c⟩
example : exported (candidate .reuse .reuse true) true = true := rfl
example : exported (candidate .reuse .reuse true) false = false := rfl
example : exported (candidate .reuse .reuse false) true = false := rfl
example : derive (candidate .erased .reuse true) = false := rfl
example : derive (candidate .reuse .linear true) = false := rfl
example : derive (candidate .linear .reuse true) = false := rfl

-- The syntax is well formed. An incomplete comparison is not a refutation.
example : (check 20 .nil (deep 4)).isSome = true := by decide +kernel
example : staged 1 (deep 4) (.univ 0) = false := rfl
example : staged 8 (deep 4) (.univ 0) = true := rfl
example : staged 8 (.pi .once .linear (.univ 0) (.univ 0) : Term 0)
    (.pi .many .linear (.univ 0) (.univ 0)) = false := rfl
example : derive (candidate .reuse .ghostReuse true) = false := rfl
example : traverse (K91C.branch (leaf 3) (leaf 4)) ⟨[],[]⟩ = ⟨[3,4],[]⟩ := rfl
end Research.K91Next
