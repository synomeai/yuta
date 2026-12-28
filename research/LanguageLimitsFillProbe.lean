import Yuta.Surface.Link
import Yuta.Surface.Parse
open Surface

namespace Limits4

def run (src : String) : Err (List String) := do
  let ms ← parse "fill" src
  let w ← load ms [("Q","I")] true
  let (grp,_) ← (groupOf (.mk "Q.T" [])).run w |>.mapError Refusal.show
  let (joined,_) ← (checkAll w).last
  let specs := ms.filter (·.of.isNone)
  let (rest,_) ← (checkAll (← load specs [] true)).last
  let reused := (checkAll (← w.beside rest)).last
  return [s!"group: {grp.1.map (·.show true)}",
    s!"fresh: {joined.insts.map fun i => (i.ref.show true,i.family)}",
    match reused with
      | .ok _ => "reused: ok"
      | .error msg => "reused: " ++ msg]

#eval show IO Unit from do
  let src ← IO.FS.readFile "research/scripts/language-limits/more/fill.yuta"
  match run src with
  | .ok xs => xs.forM IO.println
  | .error msg => throw (IO.userError msg)
end Limits4
