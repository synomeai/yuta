import research.Mixed
import research.Worlds

/-! K1e. Static use of a ghost slot vs validity in a sequential world. -/
namespace Yuta.StoreBoundary
open K1 K1b Mixed Research.Ownership Research.Worlds

-- Slot 0 carries the erased permission. Slot 1 supplies a live reusable value.
def input : T 2 := .both (.scale ghost (.var 0)) (.var 1)
def tag : Ix 1 := .pair (.var 0) (.var 0)
def result : Ty 2 := .app tag (.pair (.var 0) (.var 1))

theorem checked : Mixed.Checks mixed tag input result := by
  refine ⟨.both (.hide (.var _)) (.var _),rfl,?_⟩
  constructor <;> intro i c <;>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> decide

theorem twice : ¬ OK mixed (usage (.both input input)) := by
  intro h
  have bad := h.2 0 0
  contradiction

theorem gone : project 1 input = .both .skip (.var 1) := rfl

-- The executable side reads the payload, never the erased slot.
def payload : Run 2 → Nat → Option Nat
  | .both .skip (.var i), v => if i = 1 then some v else none
  | _, _ => none

-- A versioned request is supplied by the host, not synthesized from a ghost.
variable {w : World} {s t : State w} {r : Request} {f : Rights} {old : Nat}
def Own (s : State w) (r : Request) (old : Nat) :=
  Enabled s r ∧ (s.heap r.addr).value = some old

def renew (r : Request) : Request := { r with expected := r.expected + 1 }

def execute (s : State w) (r : Request) (prog : Run 2) :=
  (payload prog r.value).bind (fun v => commit s { r with value := v })

theorem runs (s : State w) (r : Request) : execute s r (project 1 input) = commit s r := rfl

theorem store (inv : Research.Ownership.Valid s.heap s.held f) (own : Own s r old) :
    ∃ t, execute s r (project 1 input) = some t ∧
      Research.Ownership.Valid t.heap t.held f ∧
      (∀ i k, f i = some k → t.heap i = s.heap i) ∧
      Own t (renew r) r.value ∧ (s.heap r.addr).value = some old ∧
      (∀ rs u, Runs t rs u → execute u r (project 1 input) = none) := by
  obtain ⟨t,ok,safe,frame,val,held,rev,_⟩ := storeCorrect r s f inv own.1
  refine ⟨t,ok,safe,frame,⟨⟨own.1.1,?_,?_⟩,val⟩,own.2,?_⟩
  · exact (congrArg Nat.succ own.1.2.1).trans rev.symm
  · rw [held]; exact own.1.2.2
  · exact fun _ _ history => noReplay ok history own.1.2.1

-- Same world, address, generation, payload and held rights. A write of
-- the existing value defeats a check based only on contents/generation.
def weak (s : State w) (r : Request) (old : Nat) :=
  r.target = w ∧ s.held r.addr = some r.gen ∧ (s.heap r.addr).value = some old

theorem sameValue :
    ∃ t, Own initialState (branch 0) 0 ∧
      execute initialState (branch 0) (project 1 input) = some t ∧
      weak t (branch 0) 0 ∧ ¬ Own t (branch 0) 0 ∧
      execute t (branch 0) (project 1 input) = none ∧
      execute t (renew (branch 0)) (project 1 input) ≠ none := by
  refine ⟨applyStore initialState (branch 0),⟨⟨rfl,rfl,rfl⟩,rfl⟩,rfl,⟨rfl,rfl,rfl⟩,?_,rfl,?_⟩
  · intro h; have bad : (0 : Nat) = 1 := h.1.2.1; contradiction
  · decide

-- A proof in Prop is duplicable. Exclusivity also needs a linear slot
-- and a unique committed state held outside the pure model.
example (h : Own s r old) : Own s r old ∧ Own s r old := ⟨h,h⟩

end Yuta.StoreBoundary
