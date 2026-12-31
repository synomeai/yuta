import Std

/-! Static region depths, immutable edges including closure environments.
The heap is logical. No edge counts or region tags are needed in payloads. -/
namespace Regions
structure Ref where
  depth : Nat
  slot : Nat
  deriving DecidableEq, Repr
structure Node where
  value : Nat
  edges : List Ref
  deriving DecidableEq, Repr
abbrev Heap := Ref → Option Node

def Present (h : Heap) (r : Ref) := ∃ n, h r = some n
def OK (h : Heap) := ∀ r n, h r = some n →
  ∀ q ∈ n.edges, q.depth ≤ r.depth ∧ Present h q
def Roots (h : Heap) (limit : Nat) (xs : List Ref) :=
  ∀ r ∈ xs, r.depth < limit ∧ Present h r

-- Local construction rule. Older cells do not acquire younger edges.
def add (h : Heap) (p : Ref) (n : Node) : Heap := fun r => if r = p then some n else h r
theorem addOK {h p n} (ok : OK h) (empty : h p = none)
    (args : ∀ q ∈ n.edges, q.depth ≤ p.depth ∧ Present h q) : OK (add h p n) := by
  intro r m eq q member
  have prior : q.depth ≤ r.depth ∧ Present h q := by
    by_cases e : r = p
    · subst r; simp [add] at eq; subst m; exact args q member
    · exact ok r m (by simpa [add,e] using eq) q member
  obtain ⟨le,t,ht⟩ := prior
  have ne : q ≠ p := by intro e; subst q; simp [empty] at ht
  exact ⟨le,t,by simp [add,ne,ht]⟩

def pop (h : Heap) (k : Nat) : Heap := fun r => if r.depth < k then h r else none

theorem popOK {h} (ok : OK h) (k) : OK (pop h k) := by
  intro r n eq q member
  by_cases e : r.depth < k
  · obtain ⟨le,t,ht⟩ := ok r n (by simpa [pop,e] using eq) q member
    exact ⟨le,t,by simp [pop,Nat.lt_of_le_of_lt le e,ht]⟩
  · simp [pop,e] at eq

def read (h : Heap) (r : Ref) : List Nat → Option Nat
  | [] => (h r).map Node.value
  | i::is => do
    let n ← h r
    let q ← n.edges[i]?
    read h q is

-- Even arbitrary overwrites of the released suffix cannot affect these reads.
theorem stable {h h' : Heap} {k} (ok : OK h)
    (same : ∀ p, p.depth < k → h' p = h p) (r : Ref) (old : r.depth < k)
    (path : List Nat) : read h' r path = read h r path := by
  induction path generalizing r with
  | nil => simp [read,same r old]
  | cons i is ih =>
    simp only [read,same r old]
    cases eq : h r with
    | none => rfl
    | some n =>
      cases edge : n.edges[i]? with
      | none => simp [edge]
      | some q =>
        have le := (ok r n eq q (List.mem_of_getElem? edge)).1
        simpa [edge] using ih q (Nat.lt_of_le_of_lt le old)

theorem reclaim {h k xs} (ok : OK h) (roots : Roots h k xs) :
    OK (pop h k) ∧ Roots (pop h k) k xs ∧
    ∀ r ∈ xs, ∀ path, read (pop h k) r path = read h r path := by
  refine ⟨popOK ok k,?_,?_⟩
  · intro r mem
    obtain ⟨lt,n,hn⟩ := roots r mem
    exact ⟨lt,n,by simp [pop,lt,hn]⟩
  · intro r mem path
    exact stable ok (fun p l => by simp [pop,l]) r (roots r mem).1 path

-- A result closure in the parent arena hides a local pointer.
def parent : Ref := ⟨0,0⟩
def child : Ref := ⟨1,0⟩
def bad := add (add (fun _ => none) child ⟨7,[]⟩) parent ⟨0,[child]⟩
example : Roots bad 1 [parent] ∧ read bad parent [0] = some 7 ∧
    read (pop bad 1) parent [0] = none := by
  refine ⟨?_,by decide,by decide⟩
  intro r mem
  simp at mem; subst r
  exact ⟨by decide,_,rfl⟩

-- Allocating one temporary per step with at most one live item.
def peak (reset : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if reset then max 1 (peak reset n) else peak reset n + 1
theorem unbounded (n) : peak false n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [peak,ih]
theorem scopedPeak (n) : peak true n ≤ 1 := by
  induction n with
  | zero => decide
  | succ n ih => simp [peak,ih]
#print axioms addOK
#print axioms reclaim
#print axioms stable
end Regions

namespace Regions

-- One private depth for an owner. Outer observers are strictly older.
-- Temporary views in deeper regions may point to the owner arbitrarily.
def resume (h : Heap) (p : Ref) (v : Nat) :=
  add (pop h (p.depth+1)) p ⟨v,[]⟩

theorem resumeOwner {h : Heap} {p : Ref} {xs} {before : Nat} (v : Nat)
    (ok : OK h) (ownsLeaf : h p = some ⟨before,[]⟩) (outside : Roots h p.depth xs) :
    OK (resume h p v) ∧ read h p [] = some before ∧ read (resume h p v) p [] = some v ∧
    (∀ r, p.depth < r.depth → resume h p v r = none) ∧
    (∀ r ∈ xs, ∀ path, read (resume h p v) r path = read h r path) := by
  have base := popOK ok (p.depth+1)
  refine ⟨?_,by simp [read,ownsLeaf],by simp [read,resume,add],?_,?_⟩
  · intro r n eq q mem
    by_cases e : r = p
    · subst r; simp [resume,add] at eq; subst n; simp at mem
    · have prior : pop h (p.depth+1) r = some n := by simpa [resume,add,e] using eq
      obtain ⟨le,t,ht⟩ := base r n prior q mem
      refine ⟨le,?_⟩
      by_cases a : q = p
      · subst q; exact ⟨⟨v,[]⟩,by simp [resume,add]⟩
      · exact ⟨t,by simp [resume,add,a,ht]⟩
  · intro r gt
    have ne : r ≠ p := by intro e; subst r; omega
    simp [resume,add,pop,ne,show ¬ r.depth < p.depth + 1 by omega]
  · intro r old path
    refine stable ok (k := p.depth) ?_ r (outside r old).1 path
    intro q lt
    have ne : q ≠ p := by intro e; subst q; omega
    simp [resume,add,ne,pop,show q.depth < p.depth + 1 by omega]

#print axioms resumeOwner
end Regions
