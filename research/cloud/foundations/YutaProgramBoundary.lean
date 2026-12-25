import Init

/- Lean 4.36.0. An experiment in sharing a program as data.
   Lean stands in for the pure logic. This is not the v3 semantics.
   p and q are distinct cells by construction. No ownership or native backend. -/
namespace YutaBoundary

inductive Op where
  | readP | readQ | writePY | writeQX | writeQY | halt | jump (target : Nat)

abbrev Program := List Op

structure State where
  p : Nat
  q : Nat
  x : Nat := 0
  y : Nat := 0

inductive Result where
  | done (s : State)
  | fault
  | cutoff (pc : Nat) (s : State)

-- The interpreter is total even when the represented program diverges.
def run (c : Program) : Nat → Nat → State → Result
  | 0, pc, s => .cutoff pc s
  | n+1, pc, s =>
    match c[pc]? with
    | none => .fault
    | some .halt => .done s
    | some (.jump dst) => run c n dst s
    | some .readP => run c n (pc+1) { s with x := s.p }
    | some .readQ => run c n (pc+1) { s with y := s.q }
    | some .writePY => run c n (pc+1) { s with p := s.y }
    | some .writeQX => run c n (pc+1) { s with q := s.x }
    | some .writeQY => run c n (pc+1) { s with q := s.y }

def good : Program := [.readP, .readQ, .writePY, .writeQX, .halt]
def bad : Program := [.readP, .readQ, .writePY, .writeQY, .halt]
def spin : Program := [.jump 0]

-- A fixed instruction budget is part of THIS test specification.
def SwapSpec (c : Program) : Prop :=
  ∀ a b, ∃ t, run c 5 0 { p := a, q := b } = .done t ∧
    t.p = b ∧ t.q = a

theorem goodOK : SwapSpec good := by
  intro a b
  exact ⟨{ p := b, q := a, x := a, y := b }, rfl, rfl, rfl⟩

theorem badRejected : ¬ SwapSpec bad := by
  intro h
  obtain ⟨t, ht, _, hq⟩ := h 7 9
  change Result.done { p := 9, q := 9, x := 7, y := 9 } = .done t at ht
  cases ht
  cases hq

theorem spinAll (n : Nat) (s : State) :
    run spin n 0 s = .cutoff 0 s := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

-- A statement only about successful returns is insufficient.
def OnReturn (c : Program) : Prop :=
  ∀ n s t, run c n 0 s = .done t → t.p = s.q ∧ t.q = s.p

theorem spinPartial : OnReturn spin := by
  intro n s t h
  rw [spinAll] at h
  cases h

theorem spinFailsSwap : ¬ SwapSpec spin := by
  intro h
  obtain ⟨_, fail, _⟩ := h 7 9
  rw [spinAll] at fail
  cases fail

-- The consumer fixes requirement R. The proof is indexed by the exact body.
structure Checked (R : Program → Prop) where
  body : Program
  evidence : R body

def approved : Checked SwapSpec := ⟨good, goodOK⟩
def project {R : Program → Prop} (pkg : Checked R) : Program := pkg.body

theorem projectSound {R : Program → Prop} (pkg : Checked R) :
    R (project pkg) := pkg.evidence

-- No second copy of the executable body is supplied to the runner.
def execute {R : Program → Prop} (pkg : Checked R) (n : Nat) (s : State) :=
  run (project pkg) n 0 s

theorem executeSwap (pkg : Checked SwapSpec) (a b : Nat) :
    ∃ t, execute pkg 5 { p := a, q := b } = .done t ∧
      t.p = b ∧ t.q = a :=
  (projectSound pkg) a b

-- A weaker requirement really can admit the loop.
def approvedPartial : Checked OnReturn := ⟨spin, spinPartial⟩

#print axioms goodOK
#print axioms badRejected
#print axioms spinAll
#print axioms spinPartial
#print axioms spinFailsSwap
#print axioms projectSound
#print axioms executeSwap
end YutaBoundary
