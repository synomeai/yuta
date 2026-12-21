import K11.H.Allocation
namespace Yuta.K11.H.Allocation.Tests
open K1 K10 K10.Z

def src := include_str "../Examples/Environment/TwoHandles.yuta"
def function : Option K7.Value := do
  let o ← (build src).toOption
  let f :: _ ← Yuta.K11.instantiate o | none
  return f

def raw (a b : Nat) : Option (Nat × Nat) := do
  let f ← function
  let .pair (some (.atom x)) (some (.atom y)) ←
    K7.run 64 [f,.atom a,.atom b] (.app (.app (.var 0) (.var 1)) (.var 2)) | none
  return (x,y)

#guard raw 7 8 == some (7,8)
#guard raw 7 7 == some (7,7)
#guard (build (src.replace "A,x,y)" "A,x,x)")).toOption.isNone

def shape : Option K7.Value → Bool
  | some (.closure (.lam (.pack (some (.var 1)) (some (.var 0)))) []) => true
  | _ => false

#guard shape function
-- Isolate native evaluation of this concrete source from the general proofs.
theorem compiled : function =
    some (.closure (.lam (.pack (some (.var 1)) (some (.var 0)))) []) := by
  have h : shape function = true := by native_decide
  unfold shape at h
  split at h
  · assumption
  · contradiction

theorem rawResult (a b : Nat) : raw a b = some (a,b) := by
  rw [raw,compiled]; rfl

def checkedPair {k : Nat} (a b : Fin k) :=
  if Allocation.check linearPair (handles a b) then raw a.val b.val else none

theorem pairResult {k : Nat} (a b : Fin k) :
    checkedPair a b = if a = b then none else some (a.val,b.val) := by
  by_cases h : a = b <;> simp [checkedPair,twoKeys,h,rawResult]

#guard checkedPair (7 : Fin 9) 8 == some (7,8)
#guard (checkedPair (7 : Fin 9) 7).isNone
#guard (checkedPair (0 : Fin 2) 1).isSome

def bothErased : Z.Env 2 := fun _ => .pass .erased
def mixedPair : Z.Env 2 := fun i => if i = 0 then .pass .linear else .pass .erased
def same : Mat D 1 2 := handles 0 0
def separate : Mat D 2 2 := handles 0 1
#guard !Allocation.check bothErased same
#guard !Allocation.check mixedPair same
#guard Allocation.check mixedPair separate
#guard Allocation.check bothErased separate
#guard Allocation.check (fun _ => .index) same
#guard !Allocation.check (fun _ => .pass .reuse) separate
#guard Allocation.check (fun _ => .pass .reuse) (fun (_ : Fin 1) (_ : Fin 2) => (0 : D))

-- Looking only at surviving code fails even for a live + erased pair.
def bound (g : Z.Env 2) := act same (UseTree.weight ∘ g) 0
#guard (bound mixedPair).get 1 == Q.once
#guard (bound mixedPair).get 0 == Q.many
#guard (bound bothErased).get 1 == Q.none
#guard (bound bothErased).get 0 == Q.many

-- Distinct identities alone do not guarantee readiness or freshness.
open Authority
def ticket : Boundary.Ticket := ⟨8,0⟩
def ready (i : Fin 2) : Cell :=
  if i = 0 then ⟨ticket,.ready⟩ else ⟨Boundary.next ticket,.ready⟩
def left : Mixed.Demand 2 := basis 0
def right : Mixed.Demand 2 := basis 1
def start (d : Mixed.Demand 2) (i : Fin 2) :=
  Authority.localUpdate (Allocation.take ready (act separate d)) i
    (fun s => move s ticket .start)
#guard (start left 0).isSome
#guard (start left 1).isNone
#guard (start right 1).isNone
#guard ((start (fun j => left j + right j) 0).map fun heap =>
  heap 0 == some ⟨ticket,.busy⟩ && heap 1 == some (ready 1)) == some true

def blank : Mat D 1 2 := fun _ _ => 0
#guard Allocation.check linearPair blank
#guard !cover linearPair blank (fun _ => true)
#guard cover bothErased separate (fun _ => true)
#guard cover mixedPair separate (fun _ => true)
#guard !cover bothErased same (fun _ => true)
#guard !cover (fun _ => .index) separate (fun _ => true)

-- Declaring two numbers to be different keys would be unsound if both
-- are provider aliases. Resolve identities before constructing the matrix.
def resolve (n : Nat) : Fin 2 := if n == 7 || n == 8 then 0 else 1
#guard Allocation.check linearPair (handles (7 : Fin 9) 8)
#guard !Allocation.check linearPair (handles (resolve 7) (resolve 8))
#guard Allocation.check linearPair (handles (resolve 7) (resolve 9))

-- Repeated access in sequence can be legitimate when authority advances.
#guard exec (ready 0) [(ticket,.start),(ticket,.commit),(ticket,.resume),
  (Boundary.next ticket,.submit),(Boundary.next ticket,.start)] ==
  ⟨Boundary.next ticket,.busy⟩

-- The saturated count cannot implement a two-half read budget.
def tally : Nat → Q
  | 0 => 0
  | n+1 => tally n + 1

theorem halvesLost : ¬ ∃ allowed : Q → Prop, ∀ n, allowed (tally n) ↔ n ≤ 2 := by
  rintro ⟨p,h⟩
  have two := (h 2).mpr (by decide)
  have three := (h 3).mp two
  contradiction

-- The host cannot infer exclusive identity solely from a pair of numbers.
theorem unknownAliases : ¬ ∃ test : Nat → Nat → Prop, ∀ (key : Nat → Fin 2) x y,
    test x y ↔ key x ≠ key y := by
  rintro ⟨test,h⟩
  have yes := (h resolve 7 9).mpr (by decide)
  exact ((h (fun _ => 0) 7 9).mp yes) rfl

end Yuta.K11.H.Allocation.Tests
