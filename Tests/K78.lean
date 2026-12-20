import research.K78

namespace Research.K78.Tests
def zero : Heap := fun _ => 0
def yes : Permit := fun _ _ => true

-- Two individually accepted clients, incompatible across a successful write.
def one (g : Heap) (b : Bool) := ask (.put b (ticket g b)) (fun _ => ret b)
example : Valid zero (one zero false) := ⟨rfl,trivial,trivial⟩
example : ¬ Valid zero (K76.bind (one zero false) (fun _ b => one zero b)) :=
  replay zero false

-- The client can use the old version on refusal or update the untouched cell.
def attempt (g : Heap) := ask (.put false (ticket g false)) ret
def handoff (g : Heap) (success : Bool) (h : Heap) :=
  h = if success then bump g false else g
example (g : Heap) : Valid g (K76.bind (attempt g) (fun _ b => one g b)) := by
  apply link g (attempt g) (one g) (handoff g)
  · exact ⟨rfl,rfl,rfl⟩
  · intro b h e
    unfold handoff at e
    subst h
    cases b <;> exact ⟨rfl,trivial,trivial⟩

example : result (execute direct yes zero 0 (client zero)) = some (payload 1) := rfl
example : result (execute packed yes (migrate (fun _ => 9)) 0 (client zero)) =
    some (payload 10) := rfl
example : result (execute packed (fun _ _ => false) (migrate zero) 0 (client zero)) =
    some (payload 0) := rfl

-- Identical values after migration do not authorize an old ticket.
example : ¬ Valid (bump zero false) (one zero false) := by
  intro h
  have bad : (0 : Nat) = 1 := congrArg Prod.snd h.1
  contradiction

-- If only the first request is permitted, rewinding the cursor changes the result.
def once : Permit := fun i _ => decide (i = 0)
example : result (execute direct once zero 1 (client zero)) ≠
    result (execute packed once (migrate zero) 0 (client zero)) := by
  change some (payload 0) ≠ some (payload 1)
  simp [payload]

-- A malformed request is rejected in the source and runs if deployed unchecked.
example : K76.run (model yes) (wrong zero false) ⟨zero,zero,0⟩ = none := rfl
example : result (execute direct yes zero 0 (wrong zero false)) = some (payload 1) := rfl
example (c : Instr) : ¬ Certified zero (wrong zero false) c := fun h => mixed _ _ h.1

-- Both branches use the data from the installed provider, not a fixed selector.
example : execute direct yes zero 0 (client zero) =
    some ([false,true],bump zero false,1,payload 1) := rfl
example : execute packed yes (migrate (bump zero false)) 0 (client zero) =
    some ([true,true],bump (bump zero false) true,1,payload 1) := by
  rw [← upgrade]; rfl
end Research.K78.Tests

namespace Research.K78.Tests
example : issue zero (wrong zero false) = none := rfl
example : issue zero (twice zero true) = none := rfl
example : issue zero (client zero) = build (client zero) := rfl
example : issue (bump zero true) (client zero) = none := rfl
example : issue zero (K76.bind (attempt zero) (fun _ b => one zero b)) |>.isSome := rfl
end Research.K78.Tests

namespace Research.K78.Tests
-- A second copy of a previously issued instruction can still run, even
-- though rechecking the same source in the updated world would fail.
theorem oldImage :
    ∃ c, issue zero (one zero false) = some c ∧
      exec direct yes zero 0 c = some ([true],bump zero false,1,payload 1) ∧
      issue (bump zero false) (one zero false) = none ∧
      exec direct yes (bump zero false) 1 c =
        some ([true],bump (bump zero false) false,2,payload 2) :=
  ⟨emitTree (.pack (some (.var 0)) none) (one zero false),rfl,rfl,rfl,rfl⟩
end Research.K78.Tests
