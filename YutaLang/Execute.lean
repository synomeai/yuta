import research.UK4.Agreement

/-! Commands on one source, without laws. The project is checked by UK and
runs on the UK4 machine. -/
namespace YutaLang.Execute
open Rows Laws Std.Internal.Parsec Std.Internal.Parsec.String

def process (cmd : String) (f : File) (args : List String)
    (selected : Option String := none) : E String := do
  let p ← UK35.Bridge.compile f
  if let some name := selected then
    let _ ← p.source.operation name
  let entry := selected <|> (if let [s] := f.signatures then some s.fn else none)
  let label := s!"Spec.{f.spec} Impl.{f.impl} " ++ match entry with
    | some name => s!"entry {name}"
    | none => s!"{p.exports.length} functions"
  let run := fun name arg => do UK4.Agreement.direct (← UK4.prepare p name) arg
  match cmd,args with
  | "run",[arg] =>
    let some name := entry | throw "select a function before the constructor expression"
    run name arg
  | "run",[name,arg] =>
    if selected.isSome then throw "project entry already selected"
    run name arg
  | "run",_ => throw "expected one constructor expression"
  | "check",[] => return s!"checked {label}"
  | "build",[] => return s!"built {label}"
  | _,_ => throw "expected check, build or run"

-- Typecheck a split implementation while its proof is still pending.
-- A successful result never creates a proof or a verified library.
def processImpl (cmd spec impl : String) (args : List String) : E String := do
  let s ← readSpec spec
  let _ ← goals s
  let f ← (ws *> implP s <* eof).run impl
  let result ← process cmd f args
  return if cmd == "check" then result ++ " (laws unverified)" else result

end YutaLang.Execute
