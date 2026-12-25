import research.UK2.Preserve

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one .yuta file")
  discard <| IO.ofExcept (UK2.verifyIdentity (← IO.FS.readFile file))
  IO.println "UK2: structural identity proof checked for every input"
