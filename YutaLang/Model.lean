import research.UKModel.Driver
import research.UK4.Driver

namespace YutaLang.Model

private def checked (spec src proof : String) : IO Input := do
  let i ← IO.ofExcept (readInput spec src proof)
  match UKModel.Lower.verifyAll i with
  | .error msg => throw (IO.userError ("error: " ++ msg))
  | .ok _ => return i

-- Build and certify each offer independently, including the previous one.
-- UK4.Program.invoke_success relates VM output to this project's observation.
def verify (spec src proof : String) (args : List String)
    (previous : Option (String × String) := none) : IO UInt32 := do
  if let some (old,cert) := previous then
    discard <| checked spec old cert
  let p ← checked spec src proof
  match args with
  | [] => IO.println s!"verified Spec.{p.project.spec} Impl.{p.project.impl} {UKModel.Lower.publicNames p}"
  | ["--batch",name] =>
    let op ← IO.ofExcept (UK4.prepare p.project name)
    let stdin ← IO.getStdin
    repeat
      let row ← stdin.getLine
      if row.isEmpty then break
      IO.println (← IO.ofExcept (op.invoke row.trimAscii.toString))
  | [name,x] =>
    let op ← IO.ofExcept (UK4.prepare p.project name)
    IO.println (← IO.ofExcept (op.invoke x))
  | _ => return 2
  return 0

end YutaLang.Model
