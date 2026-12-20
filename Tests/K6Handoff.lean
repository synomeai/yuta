import research.K6Handoff
import Tests.K5

namespace Research.K6.Handoff.Tests
open Yuta.K2 Yuta.K2.Conv Yuta.K2.Conv.Strategy Encoded Linked K5

-- Use the actual preflight and product selection paths.
def auditRun (b : Provider) (s : Policy) (t : Term 4) (p n : Nat) :=
  (do
    let binding ← link .available b b b
    let receiver ← prepare s t
    let .done (tr,out) := run binding receiver K5.initial p n | none
    return (tr,out.slots 0,(out.heap p).gen) : Option (List Event × Handle × Nat))

example : auditRun .direct .name direct 5 8 =
    some ([.alloc .direct 5 8 (some ⟨5,0⟩),.free .direct ⟨5,0⟩],⟨7,0⟩,1) := rfl
example : auditRun .preflight .value viaRelay 5 0 =
    some ([.alloc .preflight 5 0 (some ⟨5,0⟩),.free .preflight ⟨5,0⟩],⟨7,0⟩,1) := rfl
example : auditRun .direct .value viaRelay 7 9 =
    some ([.alloc .direct 7 9 none],⟨7,0⟩,0) := rfl

-- A second opening and dropping the receiver both fail before any request.
#guard (Conv.infer 12 (consumerCtx .linear) (twice .linear)).isSome
#guard (prepare .name (twice .linear)).isNone
#guard (prepare .value (.var 2)).isNone
#guard (prepare .name (.var 0)).isNone

-- Duplicate or reversed references do not denote a valid result.
example : resolve (1,1) (table 42 ⟨5,0⟩) = none := rfl
example : resolve (0,1) (table 42 ⟨5,0⟩) = none := rfl

open K5.Tests
example : discharge .direct granted 42 none = .fault granted := rfl
example : discharge .direct granted 42 (some (41,⟨5,0⟩)) = .fault granted := rfl
-- Even Old with the same recorded length may not be consumed as New.
example : discharge .direct granted 0 (some (0,⟨7,0⟩)) = .fault granted := rfl
example : discharge .direct granted 42 (some (42,⟨5,0⟩)) =
    .done ([.alloc .direct 5 42 (some ⟨5,0⟩),.free .direct ⟨5,0⟩],pop granted) := rfl

-- The old and new calls use identical slot numbers. Never cache resolved handles.
def again : Packet 2 :=
  ⟨Ownership.write (pop granted).heap 5 42,
    Ownership.put (pop granted).localRights 5 (some 1),Fin.cases ⟨5,1⟩ K5.initial.slots⟩
example : request .direct (pop granted) 5 42 = .granted again := rfl
example : discharge .direct again 42 (resolve (1,0) (table 42 (granted.slots 0))) =
    .fault again := rfl
example : discharge .direct again 42 (resolve (1,0) (table 42 (again.slots 0))) =
    .done ([.alloc .direct 5 42 (some ⟨5,1⟩),.free .direct ⟨5,1⟩],pop again) := rfl

end Research.K6.Handoff.Tests
