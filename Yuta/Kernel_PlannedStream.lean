import Yuta.Kernel_SymbolicStream

/-! Each plan updates only the scores needed by its continuations.
The tree reductions also keep the counts needed across chunk boundaries. -/
namespace StreamPlans
open SymbolicStream
inductive Event where | a | b | c deriving DecidableEq
open Event

example : score [[a,b]] [] = score [[a,b]] [a] ∧ ¬ Future [[a,b]] [] [a] := by
  refine ⟨rfl, fun h => ?_⟩
  have e := h [b]; revert e; decide

def cross : List (List Event) := [[a,a],[a,b],[b,a],[b,c]]
def dual := cross.map List.reverse
def repeated : List (List Event) := [[a,a,b]]
def mixed : List (List Event) := [[a],[a,a],[a,a]]

private theorem unitScore (p : List Event) : score [[]] p = 1 := by simp [score,hits]

namespace CrossLeft
def view := registers cross [b] [c]
def update (s : Registers) : Event → Registers
  | .a => ⟨s.value + (s.first + s.second), s.first + 1, s.second⟩
  | .b => ⟨s.value + s.first, s.first, s.second + 1⟩
  | .c => ⟨s.value + s.second, s.first, s.second⟩

theorem step (p : List Event) (x : Event) : update (view p) x = view (p ++ [x]) := by
  cases x <;> simp only [update,view,registers,delta,← unitScore p] <;> rfl

-- The score increment on a is already the sum of the two stored counts.
theorem increment (p : List Event) :
    (view p).first + (view p).second = score [[a],[b]] p := by
  change score [[a]] p + score [[b]] p = _
  simp [score]

theorem exactView (p q : List Event) : view p = view q ↔ Future cross p q :=
  registers_exact cross [b] [c] update step p q

theorem scan (xs : List Event) :
    (xs.foldl update ⟨0,0,0⟩).value = score cross xs :=
  congrArg Registers.value (certify update view step [] xs)
end CrossLeft

namespace CrossRight
def view := registers dual [a] [b]
def update (s : Registers) : Event → Registers
  | .a => ⟨s.value + s.first, s.first + 1, s.second + 1⟩
  | .b => ⟨s.value + s.second, s.first + 1, s.second⟩
  | .c => ⟨s.value, s.first, s.second + 1⟩

theorem step (p : List Event) (x : Event) : update (view p) x = view (p ++ [x]) := by
  cases x <;> simp only [update,view,registers,delta,← unitScore p] <;> rfl

theorem exactView (p q : List Event) : view p = view q ↔ Future dual p q :=
  registers_exact dual [a] [b] update step p q

theorem scan (xs : List Event) :
    (xs.foldl update ⟨0,0,0⟩).value = score dual xs :=
  congrArg Registers.value (certify update view step [] xs)
end CrossRight

namespace RepeatLeft
def view := registers repeated [b] [b,a]
def update (s : Registers) : Event → Registers
  | .a => ⟨s.value, s.first + s.second, s.second + 1⟩
  | .b => ⟨s.value + s.first, s.first, s.second⟩
  | .c => s

theorem step (p : List Event) (x : Event) : update (view p) x = view (p ++ [x]) := by
  cases x <;> simp only [update,view,registers,delta,← unitScore p] <;> rfl

theorem exactView (p q : List Event) : view p = view q ↔ Future repeated p q :=
  registers_exact repeated [b] [b,a] update step p q

theorem scan (xs : List Event) :
    (xs.foldl update ⟨0,0,0⟩).value = score repeated xs :=
  congrArg Registers.value (certify update view step [] xs)
end RepeatLeft

namespace RepeatRight
def view := registers (repeated.map List.reverse) [a] [a,a]
def update (s : Registers) : Event → Registers
  | .a => ⟨s.value + s.first, s.first + s.second, s.second⟩
  | .b => ⟨s.value, s.first, s.second + 1⟩
  | .c => s

theorem step (p : List Event) (x : Event) : update (view p) x = view (p ++ [x]) := by
  cases x <;> simp only [update,view,registers,delta,← unitScore p] <;> rfl

theorem exactView (p q : List Event) : view p = view q ↔ Future (repeated.map List.reverse) p q :=
  registers_exact (repeated.map List.reverse) [a] [a,a] update step p q

theorem scan (xs : List Event) :
    (xs.foldl update ⟨0,0,0⟩).value = score (repeated.map List.reverse) xs :=
  congrArg Registers.value (certify update view step [] xs)
end RepeatRight

namespace Mixed
-- A constant term in the derived score makes the initial increment one.
def view (p : List Event) := (score mixed p, score (part a mixed) p)
def update (s : Nat × Nat) : Event → Nat × Nat
  | .a => (s.1 + s.2, s.2 + 2)
  | _ => s

theorem step (p : List Event) (x : Event) : update (view p) x = view (p ++ [x]) := by
  cases x <;> simp only [update,view,delta] <;>
    first | rfl | rw [← show score [[],[]] p = 2 by simp [score,hits]]; rfl

theorem exactView (p q : List Event) : view p = view q ↔ Future mixed p q :=
  ⟨fun h t => congrArg Prod.fst (congruent update view step h t),
   fun h => Prod.ext (now _ h) (now _ (forced _ h a))⟩

theorem scan (xs : List Event) : (xs.foldl update (0,1)).1 = score mixed xs :=
  congrArg Prod.fst (certify update view step [] xs)
end Mixed

-- Reading from the right reverses every pattern. For mixed the patterns
-- are palindromes, so the same two counters work in either direction.
def runCross (xs : List Event) :=
  (xs.foldr (fun x s => CrossRight.update s x) ⟨0,0,0⟩).value
def runDual (xs : List Event) := (xs.foldl CrossRight.update ⟨0,0,0⟩).value
def runRepeat (xs : List Event) := (xs.foldl RepeatLeft.update ⟨0,0,0⟩).value
def runMixed (xs : List Event) := (xs.foldl Mixed.update (0,1)).1

theorem okCross (xs : List Event) : runCross xs = score cross xs := by
  rw [runCross, ← List.foldl_reverse, CrossRight.scan]
  exact mirror cross xs
theorem okDual (xs : List Event) : runDual xs = score dual xs := CrossRight.scan xs
theorem okRepeat (xs : List Event) : runRepeat xs = score repeated xs := RepeatLeft.scan xs
theorem okMixed (xs : List Event) : runMixed xs = score mixed xs := Mixed.scan xs

theorem CrossLeft.result (xs : List Event) :
    (xs.foldr (fun x s => update s x) ⟨0,0,0⟩).value = score dual xs := by
  rw [← List.foldl_reverse, scan]
  exact mirror dual xs

theorem RepeatRight.result (xs : List Event) :
    (xs.foldr (fun x s => update s x) ⟨0,0,0⟩).value = score repeated xs := by
  rw [← List.foldl_reverse, scan]
  exact mirror repeated xs

theorem Mixed.result (xs : List Event) :
    (xs.foldr (fun x s => update s x) (0,1)).1 = score mixed xs := by
  rw [← List.foldl_reverse, scan]
  exact mirror mixed xs

-- Chunk summaries retain counts on both sides of each possible cut.
namespace CrossTree
structure State where
  na : Nat
  aa : Nat
  ab : Nat
  nb : Nat
  ba : Nat
  bc : Nat
  nc : Nat

def view (p : List Event) : State :=
  ⟨hits [a] p, hits [a,a] p, hits [a,b] p, hits [b] p, hits [b,a] p, hits [b,c] p, hits [c] p⟩

def merge (l r : State) : State :=
  ⟨r.na + l.na, r.aa + (l.na * r.na + l.aa), r.ab + (l.na * r.nb + l.ab),
   r.nb + l.nb, r.ba + (l.nb * r.na + l.ba), r.bc + (l.nb * r.nc + l.bc), r.nc + l.nc⟩

theorem law (p q : List Event) : merge (view p) (view q) = view (p ++ q) := by
  simp only [merge,view,SymbolicStream.append,cuts,hits,Nat.one_mul,Nat.mul_one]

def out (s : State) := s.aa + (s.ab + (s.ba + s.bc))
theorem result (t : Tree Event) : out (reduce view merge t) = score cross (flat t) := by
  rw [treeCorrect view merge law]
  simp [out,view,cross,score]
end CrossTree

namespace DualTree
-- Store reversed patterns in the same slots, without reversing the input.
def view (p : List Event) : CrossTree.State :=
  ⟨hits [a] p, hits [a,a] p, hits [b,a] p, hits [b] p, hits [a,b] p, hits [c,b] p, hits [c] p⟩

theorem reverseView (p : List Event) : view p = CrossTree.view p.reverse := by
  have rev (w : List Event) : hits w p.reverse = hits w.reverse p := by
    simpa using SymbolicStream.reverse w.reverse p
  simp [view,CrossTree.view,rev]

def merge (l r : CrossTree.State) := CrossTree.merge r l
theorem law (p q : List Event) : merge (view p) (view q) = view (p ++ q) := by
  rw [merge,reverseView,reverseView,reverseView,CrossTree.law,List.reverse_append]

theorem result (t : Tree Event) : CrossTree.out (reduce view merge t) = score dual (flat t) := by
  rw [treeCorrect view merge law]
  simp [CrossTree.out,view,dual,cross,score]
end DualTree

namespace RepeatTree
structure State where
  na : Nat
  aa : Nat
  aab : Nat
  ab : Nat
  nb : Nat

def view (p : List Event) : State :=
  ⟨hits [a] p, hits [a,a] p, hits [a,a,b] p, hits [a,b] p, hits [b] p⟩

def merge (l r : State) : State :=
  ⟨r.na + l.na, r.aa + (l.na * r.na + l.aa),
   r.aab + (l.na * r.ab + (l.aa * r.nb + l.aab)),
   r.ab + (l.na * r.nb + l.ab), r.nb + l.nb⟩

theorem law (p q : List Event) : merge (view p) (view q) = view (p ++ q) := by
  simp only [merge,view,SymbolicStream.append,cuts,hits,Nat.one_mul,Nat.mul_one]

theorem result (t : Tree Event) : (reduce view merge t).aab = score repeated (flat t) := by
  rw [treeCorrect view merge law]
  simp [view,repeated,score]
end RepeatTree

namespace MixedTree
def view (p : List Event) := (hits [a] p, hits [a,a] p)
def merge (l r : Nat × Nat) := (r.1 + l.1, r.2 + (l.1 * r.1 + l.2))
theorem law (p q : List Event) : merge (view p) (view q) = view (p ++ q) := by
  simp only [merge,view,SymbolicStream.append,cuts,hits,Nat.one_mul,Nat.mul_one]

def out (s : Nat × Nat) := s.1 + (s.2 + s.2)
theorem result (t : Tree Event) : out (reduce view merge t) = score mixed (flat t) := by
  rw [treeCorrect view merge law]
  simp [out,view,mixed,score]
end MixedTree

end StreamPlans
