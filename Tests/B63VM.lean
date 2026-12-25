import research.UK4.Driver

-- Compile only once. Each line has an input and the physical slot model's result.
def main : IO Unit := do
  let src ← IO.FS.readFile "Examples/B63/Ring.yuta"
  let result := (YutaLang.Rows.parseRows src).bind fun f => do
    let p ← UK35.Bridge.compile f
    UK4.prepare p "run" |>.map fun a => Sigma.mk p a
  let .ok ⟨_,a⟩ := result | throw (IO.userError "cannot prepare B63")
  if (a.input "Zero").isOk then throw (IO.userError "accepted zero capacity")
  if (a.invoke "Begin" 0).isOk then throw (IO.userError "ignored exhausted budget")
  let stdin ← IO.getStdin
  let mut count := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let [script,want] := line.trimAscii.toString.splitOn "\t" | throw (IO.userError "bad row")
    let check : Except String String := do
      let x ← a.input script
      let w ← a.validate x 2048 512
      UK4.render 256 a.op.output w.value
    match check with
    | .ok v => unless v == want do throw (IO.userError s!"{script}: {v} != {want}")
    | .error e => throw (IO.userError s!"{script}: {e}")
    count := count + 1
  unless count == 278 do throw (IO.userError s!"missing rows: {count}")
  IO.println s!"B63 UK4: {count} VM + kernel + slot model, one program"
