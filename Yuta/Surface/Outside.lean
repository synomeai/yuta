import Yuta.Surface.Closed
import Yuta.Surface.Choose

/-! **The outside is a part too, and its interface is one Spec.** A loop has the
text of `Tool` and of the types in it, and nobody else gives them. A tool is what
fills `Tool` (`connect`), so it is checked against the types that the loop knows,
once, when they meet. -/
namespace Outside
open Surface

/-- What the loop declares: what a tool passes and is given, what a tool is, and
what the outside may do to files. -/
def texts : List (String × String) := [
  ("Examples/Word/Word.yuta",include_str "../../Examples/Word/Word.yuta"),
  ("Examples/Word/Bytes.yuta",include_str "../../Examples/Word/Bytes.yuta"),
  ("Examples/Outside/System.yuta",include_str "../../Examples/Outside/System.yuta"),
  ("Examples/Outside/Tool.yuta",include_str "../../Examples/Outside/Tool.yuta"),
  ("Examples/Outside/World.yuta",include_str "../../Examples/Outside/World.yuta")]

def own : Err (List Module) := return (← texts.mapM fun (p,t) => parse p t).flatten

/-- A tool with the loop. -/
structure Connected where
  own : List Module
  tool : List Module
  program : Closed build (own ++ tool)

def connect (tool : List Module) : Err Connected := do
  let own ← own
  -- The loop supplies only Specs and Libraries, so its prefix stays in place.
  let tool := (← Choose.decided (own ++ tool)).drop own.length
  return ⟨own,tool,← (release (← certify build (own ++ tool))).close⟩

def exports := ["Tool.start","Tool.turn","Tool.next"]

end Outside
