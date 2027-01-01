import Yuta.Ownership_Binding_Unified
namespace Binding.Tests
open Vectors

def data : Data := ⟨2,#v[true,false]⟩
def shared : Input := ⟨0,0,data⟩
def separate : Input := ⟨1,0,data⟩
def state (n : Nat) : Heap := fun i => if i = 0 then n else 1

def sample (r : Bool) (d : Input) (n : Nat) :=
  ((program r).eval d (state n)).map fun z => (z.1.2.toList,z.2 0,z.2 1)

#guard sample false shared 2 == none
#guard sample true shared 2 == none
#guard sample true shared 3 == some ([true,false],1,1)
#guard sample false shared 3 == some ([true,false],0,1)
#guard sample false separate 2 == some ([true,false],0,0)
#guard sample true separate 2 == some ([true,false],0,1)

def useTwice (r : Bool) (n : Nat) : Option Nat := do
  let (c,h) ← (fn r).eval 0 (state n)
  let (_,j) ← force (c data) h
  let (_,k) ← force (c ⟨0,#v[]⟩) j
  pure (k 0)

#guard useTwice false 1 == none
#guard useTwice true 1 == some 1
#guard useTwice false 2 == some 0

def readRun (x : Option Nat) (f : Nat) :=
  (Dynamic.cut (A := Reading.Index) id Reading.read Reading.consume ()
    (x,f)).map fun y => (y.1.2.toList,y.2)
#guard readRun (some 2) 7 == some ([true,true],none,7)
#guard readRun (some 0) 7 == some ([],none,7)
#guard readRun none 7 == none
end Binding.Tests
