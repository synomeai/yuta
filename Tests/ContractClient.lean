import research.ContractClient

namespace Yuta.K2.Tests.ContractClient
open Conv Conv.ContractClient Mixed

-- Only the tests know concrete operations.
def good : Ops Bool Bool := ⟨id,id,id⟩
def badOld : Ops Bool Bool := ⟨Bool.not,id,id⟩
def badNext : Ops Bool Bool := ⟨id,Bool.not,id⟩
def cancel : Ops Bool Bool := ⟨Bool.not,Bool.not,id⟩

theorem inhabited : ∃ o : Ops Bool Bool, RoundTrip o.old o.read ∧ RoundTrip o.next o.read :=
  ⟨good,fun _ => rfl,fun _ => rfl⟩

def ok (o : Ops Bool Bool) :=
  ∀ x, observe o x (compile 8 api migrate) = some (.inl x)

theorem oldNeeded : RoundTrip badOld.next badOld.read ∧ ¬ ok badOld := by
  refine ⟨fun _ => rfl,fun h => ?_⟩
  have e := h false
  rw [behavior] at e
  contradiction

theorem nextNeeded : RoundTrip badNext.old badNext.read ∧ ¬ ok badNext := by
  refine ⟨fun _ => rfl,fun h => ?_⟩
  have e := h false
  rw [behavior] at e
  contradiction

-- Each provider passes with its own reader; only one is selected here.
theorem mismatchedReader : RoundTrip badNext.old badNext.read ∧
    RoundTrip badNext.next Bool.not ∧ ¬ ok badNext :=
  ⟨nextNeeded.1,fun x => by cases x <;> rfl,nextNeeded.2⟩

-- Testing the composed client alone cannot establish either contract.
theorem cancellation : ok cancel ∧ ¬ RoundTrip cancel.old cancel.read ∧
    ¬ RoundTrip cancel.next cancel.read := by
  constructor
  · intro x
    rw [behavior]
    cases x <;> rfl
  · constructor <;> intro h <;> have e := h false <;> contradiction

-- A single-use slot can hold a many-call function. The program typechecks
-- but the resource checker must reject two uses of that particular slot.
def restricted := Ctx.bind writers .linear (reader .many)
#guard (Conv.infer 8 restricted migrate == some expected)
#guard (Conv.check 8 restricted migrate).isNone
#guard (Conv.compile 8 restricted migrate).isNone

-- Use of one abstract type in place of the other is not justified.
def wrong : Term 5 := .lam .many .linear (.var 4)
  (.app (.var 2) (.app (.var 3) (.var 0)))
#guard (Conv.infer 8 api wrong).isNone
#guard (Conv.verify 8 api migrate expected).isSome

-- Wire includes a tag ignored by the reader. Preserving the decoded
-- value does not imply byte-for-byte preservation.
def encode (x : Bool) := (x,true)
def decode (w : Bool × Bool) := w.1

theorem changesRepresentation : RoundTrip encode decode ∧
    rewriteResult encode decode (false,false) = some (false,true) ∧
    (rewriteResult encode decode (false,false)).map decode = some false := by
  refine ⟨fun _ => rfl, rewriteBehavior _ _ _, preservesRead _ _ (fun _ => rfl) _⟩

end Yuta.K2.Tests.ContractClient
