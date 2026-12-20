import Tests.K4Open
import research.StatefulAcquire

namespace Yuta.K2.Tests.Stateful
open Conv Open Acquisition Research.Worlds Research.StatefulAcquire

def world : World := ⟨7,1⟩
def initial : State world := ⟨0,fun _ => ⟨0,some 0⟩,fun _ => some 0⟩
def first : Request := ⟨world,0,0,0,17⟩
def next (rev : Nat) : Request := ⟨world,rev,1,0,22⟩
def chain : Program Nat := .request first (fun rev => .request (next rev) Program.done)
def replay : Program Nat := .discard first (.request first Program.done)
def firstBad : Program Nat := .request (next 1) (fun _ => chain)

#guard (viaCPS chain initial).answer == some 2
#guard (direct chain initial).trace.length == 4
#guard ((viaCPS chain initial).state.heap 0).value == some 17
#guard ((viaCPS chain initial).state.heap 1).value == some 22
#guard (direct replay initial).answer == none
#guard (viaCPS replay initial).state.rev == 1
#guard (committed (viaCPS replay initial).trace).length == 1
#guard (viaCPS firstBad initial).answer == none
#guard (direct firstBad initial).state.rev == 0

-- The receipt selects a logical witness, not the next executable instruction.
def witness (i : Nat) := if i = 1 then value else alt
def image (i : Nat) : Plan 2 :=
  if i = 1 then .bind true (.var 0)
  else .bind true (.bind true (.app (.var 1) (.var 0)))

theorem integrated (req : Request) (s : State w) :
    direct (.request req fun i =>
      .done (emit (layout make) ((Plan.var (1 : Fin 3)).sub (Fin.cases (image i) Plan.var)))) s =
    viaCPS (.discard req (.done (some kept))) s := by
  have a : Accepted scope build indexed (.var 1) := checkSound (fuel := 8) rfl
  obtain ⟨d,h⟩ := summary_iff.mp a
  apply erasedBody (Γ := make) (b := .ghostReuse) (A := wk (wk F)) h rfl
    (c := kept) rfl witness (fun _ => wk (wk F)) image _ (fun _ => .refl _)
  · intro i
    unfold witness image
    split <;> apply scanSound (fuel := 8) <;> rfl
  · intro i
    unfold witness
    split <;> apply Conv.sound (fuel := 8) <;> rfl

end Yuta.K2.Tests.Stateful
