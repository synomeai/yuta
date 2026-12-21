import K11.H.Link

namespace Yuta.K11.H.Tests

def src : World Nat Nat Nat := fun s c =>
  if c = 2 then none else some ([c],s+1)

def machine (noise : List Nat) : World (Option Nat) Nat (Nat × Bool) :=
  fun (s,ready) i => match i with
  | none => some (noise,s,true)
  | some c => if c = 2 ∨ ready = false then none else some ([c],s+1,false)

def lower (c : Nat) := [none,some c]
def Inv (x : Nat) (y : Nat × Bool) := y = (x,false)

theorem silent : Implements src (machine []) Inv lower := by
  intro c s y h
  change y = _ at h
  subst y
  by_cases e : c = 2
  · simp [src,machine,lower,audit,cont,one,e]; exact .failed _
  · simp [src,machine,lower,audit,cont,one,e]; exact .done _ rfl

theorem leaked : ¬ Implements src (machine [0]) Inv lower := by
  intro p
  have h := p 2 0 (0,false) rfl
  simp [src,machine,lower,audit,cont,one] at h
  cases h

#guard audit src [2] 0 == ([],none)
#guard audit src [1,2,1,2] 0 == ([1],none)
#guard audit (machine []) ([1,2,1,2].flatMap lower) (0,false) == ([1],none)
#guard audit (machine [0]) (lower 2) (0,false) == ([0],none)

def pair := parallel src src
example : (audit pair [.inl 1,.inr 1] (0,0)).2 =
    (audit pair [.inr 1,.inl 1] (0,0)).2 := by decide
example : (audit pair [.inl 1,.inr 1] (0,0)).1 ≠
    (audit pair [.inr 1,.inl 1] (0,0)).1 := by decide

-- A single successful probe cannot establish contextual equivalence.
def forget : World Nat Nat Nat := fun s c =>
  if s = 0 then src s c else none
example : ∀ c, forget 0 c = src 0 c := by intro c; rfl
def twice : Client Nat (List Nat) := .ask 1 fun reply =>
  if reply == [1] then .ask 1 fun _ => .stop else .stop
#guard interact src twice 0 == ([1,1],some 2)
#guard interact forget twice 0 == ([1],none)

def testReplay : Bool :=
  match build (Interaction.source 1) with
  | .error _ => false
  | .ok o => match Composition.verify o 1 with
    | .error _ => false
    | .ok _ => replay o 1 src 0 == some ([1],none)

#guard testReplay
end Yuta.K11.H.Tests
