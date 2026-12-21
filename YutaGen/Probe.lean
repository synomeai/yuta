import YutaGen.Generate
import YutaRun.Machine

namespace YutaGen

/-- Diagnostic for the A6 calling convention. No host access. Observe the
actual VM output without using the stronger A6 postcondition as a filter. -/
def probe (defs : YutaLang.Defs) (out : YutaLang.Output) (response : String) :
    Except String String := do
  let some (.pair op .absent) := YutaRun.emit out.plan | throw "not a Store package"
  let some ty := defs.lookup "Reply" | throw "missing Reply"
  let some t := defs.lookup response | throw s!"missing {response}"
  let q ← (YutaCheck.check 16 .nil t ty).mapError reprStr
  let some reply := YutaRun.emit q | throw "reply is not executable"
  let call := [YutaRun.Code.absent,.absent,reply,.absent,.slot 0,.slot 1].foldl YutaRun.Code.app op
  let args := [YutaRun.Value.atom .request 45,.pair (.atom .left 12) (.atom .right 37)]
  let .pair .absent (.pair (.atom _ spare) (.pair (.atom _ l) (.atom _ r))) ←
    YutaRun.eval 128 args call | throw "unexpected result"
  return s!"{response}: spare={spare} left={l} right={r}"

def compareStore (ds : YutaLang.Defs) (results : List Solution) : Except String (List String) := do
  let mut lines := ["input: value=45 left=12 right=37"]
  for response in ["Granted","Denied"] do
    let mut seen := []
    for s in results, i in [1:results.length+1] do
      let obs ← probe ds s.checked response
      if !seen.contains obs then
        lines := lines ++ [s!"candidate {i} {obs}"]
        seen := obs :: seen
    if seen.length > 1 then lines := lines ++ [s!"ambiguity: {response} has {seen.length} observed outcomes"]
  return lines

end YutaGen
