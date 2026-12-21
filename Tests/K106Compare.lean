import K10.Compare
import Tests.Zero
import research.K70Borrow

namespace Yuta.K10.Compare.Tests
open Self.Tests Phases.Tests

def src := a ++ b ++ c ++ d
def original := (Z.load src).toOption.getD []
#guard defs.length == 33
#guard (inspect defs original).toOption == some (18,227)
#guard (inspect defs Z.Tests.ds false).toOption == some (18,227)
#guard negative.length == 8 && negative.all fun s =>
  (Self.load s defs).toOption.isNone && (Z.load s original).toOption.isNone

-- The surface spellings are not interchangeable for all erased binders.
#guard (Z.load indirect original).toOption.isNone
#guard (Z.load (Z.Tests.migrate indirect) Z.Tests.ds).toOption.isSome
#guard (Z.load sharedEvidence original).toOption.isSome
#guard (Z.load (Z.Tests.migrate sharedEvidence) Z.Tests.ds).toOption.isNone

def recheck (s : String) (depth : Nat) : Option Nat := do
  let k ← (Self.load s).toOption
  let z ← (Z.load s).toOption
  let (_,size) ← (inspect k z).toOption
  guard (smoke k depth 31)
  return size

#guard (recheck (repeated 4) 4) == some 166
#guard (recheck (factored 4) 4).any (· < 166)
-- Close the open K10.5 receipt over its two abstract types and linear pair.
def receipt (swap : Bool) : K7.Term 0 :=
  .lam .many .ghostReuse (.univ 0) (.lam .many .ghostReuse (.univ 0)
    (.lam .once .linear Research.K70.Borrow.sides (Research.K70.Borrow.returnBoth swap)))

#guard (inspect [("receipt",receipt false)] [("receipt",lift (receipt false))]).toOption.isSome
#guard (K7.check 64 .nil (receipt true)).isNone && (Z.check (lift (receipt true))).isNone
end Yuta.K10.Compare.Tests
