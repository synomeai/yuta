import K10.Storage

namespace Yuta.K10.Storage
open Retry

namespace Forward
def device : Device where
  State := Records
  load := id
  read := id
  step s x ok := if ok then s ++ [x] else s

theorem correct : Contract device := ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
end Forward

namespace Reverse
structure Stack where
  newestFirst : List Request

def device : Device where
  State := Stack
  load xs := ⟨xs.reverse⟩
  read s := s.newestFirst.reverse
  step s x ok := if ok then ⟨x :: s.newestFirst⟩ else s

theorem correct : Contract device := by
  constructor <;> intros <;> simp [device]
end Reverse

def forward : Verified := ⟨Forward.device,Forward.correct⟩
def reverse : Verified := ⟨Reverse.device,Reverse.correct⟩

-- Deliberately weakened contract: preserves count but not order or contents.
structure Weak (d : Device) : Prop where
  initial : ∀ xs, d.read (d.load xs) = xs
  append : ∀ s x, d.read (d.step s x true) = d.read s ++ [x]
  count : ∀ s x, (d.read (d.step s x false)).length = (d.read s).length

def damaged : Device where
  State := Records
  load := id
  read := id
  step s x ok := if ok then s ++ [x] else s.reverse

theorem passesWeak : Weak damaged := by
  exact ⟨fun _ => rfl,fun _ _ => rfl,fun s _ => List.length_reverse (as := s)⟩

def prior : Records := [⟨2,40⟩,⟨3,50⟩]

def stableAt (d : Device) (xs : Records) (x : Request) :=
  d.read (d.step (d.load xs) x false) == d.read (d.load xs)

theorem counterexample {d : Device} {xs : Records} {x : Request}
    (h : stableAt d xs x = false) : ¬Contract d := by
  intro law
  simp [stableAt,law.refused] at h

theorem rejected : ¬Contract damaged :=
  counterexample (xs := prior) (x := ⟨17,600⟩) (by decide)

-- Two refusals undo the damage, so comparing only final snapshots misses it.
theorem hidden (xs : Records) (x : Request) :
    applyAll damaged x xs [false,false] = xs := by
  simp [applyAll,damaged]

-- Even two valid providers can fail to compose if physical order is copied
-- without interpreting the destination representation.
def rawCopy (s : Forward.device.State) : Reverse.device.State := Reverse.Stack.mk s

theorem rawCopyInvalid :
    ¬ (∀ s, Reverse.device.read (rawCopy s) = Forward.device.read s) := by
  intro valid
  have eq := valid prior
  change prior.reverse = prior at eq
  contradiction

-- A diagnostic can refute a contract, never establish it by sampling.
structure Candidate where
  device : Device
  proof : Option (PLift (Contract device))

def admit (c : Candidate) (xs : Records) (x : Request) : Except String Verified :=
  if stableAt c.device xs x then
    match c.proof with
    | some ⟨law⟩ => .ok ⟨c.device,law⟩
    | none => .error "missing storage contract proof"
  else .error "refused write changes existing records"

def catalog : String → Except String Candidate
  | "forward" => .ok ⟨Forward.device,some ⟨Forward.correct⟩⟩
  | "reverse" => .ok ⟨Reverse.device,some ⟨Reverse.correct⟩⟩
  | "broken" => .ok ⟨damaged,none⟩
  | _ => .error "unknown provider"

end Yuta.K10.Storage
