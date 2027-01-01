import Yuta.Surface_Recheck

namespace Tests.Recheck
open Surface Surface.Recheck

private def spec := ("s","Spec S { data Bit { On; Off; } fn bit: Bit; }")
private def impl := ("i","Impl I : S { fn bit { On } }")
private def user := ("u","Spec U { use S; fn read: Bit { bit } }")
private def client := ("c","Spec C { use U; fn see: Bit { read } }")
private def other := ("o","Spec O { data N { Z; } }")
private def files := [spec,impl,user,client,other]

private def changes (old : History) (fs : Sources) (target := Target.modules) :
    Err (List String × List String) := do
  let rs ← recheck old fs target
  return ((rs.filter (!·.reused)).map (·.name),
    (rs.filter (fun r => !r.judgment.checked.isOk)).map (·.name))

private def test : Err Bool := do
  let rs ← recheck [] files
  let old := rs.map Report.event
  unless rs.all (fun r => !r.reused && r.judgment.checked.isOk) do return false
  unless (← changes old files) == ([],[]) do return false
  -- Implementation changes do not invalidate users of an open Spec.
  let alt := ("i","Impl I : S { fn bit { Off } }")
  unless (← changes old [spec,alt,user,client,other]) == (["I"],[]) do return false
  -- A changed signature invalidates direct and indirect users. O stays cached.
  let broken := ("s","Spec S { data Bit { On; Off; } fn bit: (Bit, Bit); }") :: files.tail
  unless (← changes old broken) == (["S","I","U","C"],["I","U","C"]) do return false
  let failed := (← recheck old broken).map Report.event
  unless (← changes failed broken) == ([],["I","U","C"]) do return false
  unless (← changes failed files) == (["S","I","U","C"],[]) do return false
  -- A removed import must not leave a stale successful client.
  unless (← changes old [spec,impl,client,other]) == (["C"],["C"]) do return false
  let extra := ("e","Spec E { use U; fn extra: Bit { read } }")
  unless (← changes old (extra :: files)) == (["E"],[]) do return false
  -- A diagnostic location is part of the key, a trailing comment is not.
  unless (← changes old ((spec.1,spec.2 ++ " // ok") :: files.tail)) == ([],[]) do return false
  unless (← changes old ((spec.1,"\n" ++ spec.2) :: files.tail)) == (["S","I","U","C"],[]) do return false
  if (recheck old [("s","Spec S {")]).isOk then return false
  if (recheck old (spec :: files)).isOk then return false
  -- An open result cannot stand in for the selected linked program.
  let whole ← recheck old files .program
  let cache := whole.map Report.event
  unless (← changes cache files .program) == ([],[]) do return false
  return (← changes cache [spec,alt,user,client,other] .program) == (["program"],[])

#guard test.toOption == some true

-- A cycle has one dependency closure, even on a cold start. Breaking
-- syntax temporarily must not evict the last known results.
private def cycle : Bool := Id.run do
  let xs := [("x","Spec X { use Y; data T { T0; } }"),
             ("y","Spec Y { use X; data V { V0; } }")]
  let (.ok rs,cp) := step xs .modules [] | return false
  unless rs.map Report.reused == [false,true] && rs.all (·.judgment.checked.isOk) do return false
  let (.error _,cp) := step [("x","Spec")] .modules cp | return false
  let (.ok rs,_) := step xs .modules cp | return false
  return rs.all Report.reused

#guard cycle

-- Even an unselected implementation must be invalidated on its own edits.
private def alternatives : Err Bool := do
  let s := ("s","Spec I : S { data Bit { On; Off; } fn bit: Bit; }")
  let j := ("j","Impl J : S { fn bit { Off } }")
  let old := (← recheck [] [s,impl,j,user]).map Report.event
  let bad := ("j","Impl J : S { fn bit { missing } }")
  return (← changes old [s,impl,bad,user]) == (["J"],["J"])

#guard alternatives.toOption == some true

end Tests.Recheck
