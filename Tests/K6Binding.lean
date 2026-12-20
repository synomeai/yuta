import research.K6Binding
import Tests.K5

namespace Research.K6.BindingTime.Tests
open K5 K5.Tests Yuta.K2 Yuta.K2.Conv Yuta.K2.Conv.Strategy Yuta.Mixed Encoded

def x5 : Arg := ⟨true,true⟩
def x7 : Arg := ⟨false,true⟩
def run (s : Policy) := checkTrace .available .direct s

-- One force in each case. Only its time changes.
example : run .value (implicitLet .value x5 8 [3]) =
    some ([.alloc .direct 5 8 (some ⟨5,0⟩),.alloc .direct 5 3 none,
      .free .direct ⟨5,0⟩],⟨7,0⟩,1) := rfl
example : run .name (implicitLet .name x5 8 [3]) =
    some ([.alloc .direct 5 3 (some ⟨5,0⟩),.free .direct ⟨5,0⟩,
      .alloc .direct 5 8 (some ⟨5,1⟩),.free .direct ⟨5,1⟩],⟨7,0⟩,2) := rfl
example : run .name (bound x5 8 [3]) = run .value (bound x5 8 [3]) := rfl
example : run .value (suspended x5 8 [3]) = run .name (suspended x5 8 [3]) := rfl

-- On refusal the state alone cannot reveal reordering.
example : run .name (bound x7 8 [3]) =
    some ([.alloc .direct 7 8 none,.alloc .direct 7 3 none],⟨7,0⟩,0) := rfl
example : run .value (suspended x7 8 [3]) =
    some ([.alloc .direct 7 3 none,.alloc .direct 7 8 none],⟨7,0⟩,0) := rfl

-- Repeating the producer in place of a second read can fail while held,
-- or succeed with a different generation if the first result was released.
example : run .name (bound x5 8 [8]) =
    some ([.alloc .direct 5 8 (some ⟨5,0⟩),.alloc .direct 5 8 none,
      .free .direct ⟨5,0⟩],⟨7,0⟩,1) := rfl
example : run .value (suspended x5 8 [8]) =
    some ([.alloc .direct 5 8 (some ⟨5,0⟩),.free .direct ⟨5,0⟩,
      .alloc .direct 5 8 (some ⟨5,1⟩),.free .direct ⟨5,1⟩],⟨7,0⟩,2) := rfl
example : checkTrace .available .preflight .value (bound x5 0 [1,2]) =
    some ([.alloc .preflight 5 0 (some ⟨5,0⟩),.alloc .preflight 5 1 none,
      .alloc .preflight 5 2 none,.free .preflight ⟨5,0⟩],⟨7,0⟩,1) := rfl
example : checkTrace .restore .refuse .name (bound x5 8 [3]) =
    some ([.alloc .refuse 5 8 none,.alloc .refuse 5 3 none],⟨7,0⟩,0) := rfl

-- Drive the actual K2-generated pack, optional relay and split with closed
-- runtime markers. The handler selects the payload, or length if erased.
def lengthTag : Code 0 := .lam (.var 0)
def payloadTag : Code 0 := .lam (.lam (.var 1))
def observeCode (s : Policy) (ghost wrap : Bool) : Option (Code 0) := do
  let u : Mode := if ghost then .erased else .linear
  let p ← generate s 12 (fields u) (pack u)
  let packed := p.replace (fun i => if !ghost && i.val == 0 then payloadTag else lengthTag)
  let r ← generate s 12 (hidden u) (relay u)
  let value := if wrap then r.replace (fun _ => packed) else packed
  let c ← generate s 12 (consumerCtx u) Encoded.split
  let handler : Code 0 := if ghost && (match s with | .name => true | .value => false)
    then lengthTag else if ghost then .lam (.lam (.var 1)) else .lam (.lam (.var 0))
  let code := c.replace (fun i => if i.val == 0 then handler else value)
  match s with
  | .name => Code.run 16 code
  | .value => strictRun 16 code

theorem relayKeepsValue (s : Policy) (ghost wrap : Bool) :
    observeCode s ghost wrap = some (if ghost then lengthTag else payloadTag) := by
  cases s <;> cases ghost <;> cases wrap <;> rfl

-- A successful intervening request on a different cell is possible.
-- Keep Old at 7 and allocate a second temporary at 6 via the reference interpreter.
def nested : Program Nat 0 :=
  .alloc 5 8 (.alloc 6 3 (.free (.free .ret)) (.free .ret)) .ret
example : (exec .direct id nested K5.initial).map (fun o =>
    (o.1,(o.2.heap 5).gen,(o.2.heap 6).gen,o.2.slots 0)) =
    some ([.alloc .direct 5 8 (some ⟨5,0⟩),.alloc .direct 6 3 (some ⟨6,0⟩),
      .free .direct ⟨6,0⟩,.free .direct ⟨5,0⟩],1,1,⟨7,0⟩) := rfl

-- Same final state after two refusals, but different audit trails.
example : (exec .direct address (bound x7 8 [3]) K5.initial).map Prod.snd =
    (exec .direct address (suspended x7 8 [3]) K5.initial).map Prod.snd := rfl
example : run .name (bound x7 8 [3]) ≠ run .value (suspended x7 8 [3]) := by decide

end Research.K6.BindingTime.Tests
