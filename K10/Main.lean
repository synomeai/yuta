import YutaLang.Model
import YutaLang.Induction
import YutaLang.Thread
import YutaLang.Obligations
import YutaLang.Compare
import YutaLang.Draft
import YutaLang.LocalProof
import YutaLang.Symbolic
import YutaLang.Replay
import YutaLang.Laws
import YutaLang.Exchange
import research.UK4.Agreement
import K10
import YutaRun.Project
open Yuta.K10

private def usage := "usage: yuta exchange SPEC OLD NEW [--proofs OLD_PROOF NEW_PROOF] [--run FUNCTION INPUT] | yuta exchange --linked OLD NEW [--run FUNCTION INPUT] | yuta induct --auto SPEC SOURCE | yuta induct [--goals] SPEC SOURCE PROOF | yuta compare OLD NEW [OPTIONS] | yuta draft SPEC IMPL [OPTIONS] | yuta goals SPEC IMPL [--set ?name TERM | --binding ?name whole|fields]... | yuta compose SPEC IMPL PROOF FIRST SECOND ... | yuta replay SPEC LIB IMPL PROOF [INPUT] | yuta verify SPEC IMPL [--run FUNCTION INPUT | PROOF [FUNCTION INPUT | --batch FUNCTION]] | yuta check|run SPEC --impl IMPL [FUNCTION INPUT] | yuta check|build PROJECT.yutap | yuta run PROJECT.yutap BYTE ... | yuta check|build|run FILE.yuta [ARG ...]"

def main (args : List String) : IO UInt32 := do
  if let "exchange"::rest := args then
    return ← YutaLang.Exchange.cli rest fun spec =>
      if !YutaLang.Model.recognizes spec then none else some fun path s a b request => do
        let (some ca,some cb) := (a.proof,b.proof) | IO.eprintln "model proofs required"; return 3
        YutaLang.Model.verify s b.source cb request (some (a.source,ca)) path
  if let "induct"::rest := args then return ← YutaLang.Induction.cli rest
  if let "compare"::rest := args then return ← YutaLang.Compare.cli rest
  if let "draft"::rest := args then return ← YutaLang.Draft.cli rest
  if let "goals"::rest := args then return ← YutaLang.Goals.cli rest
  if let "local"::rest := args then return ← YutaLang.LocalProof.cli rest
  let cmd :: file :: inputs := args | IO.eprintln usage; return 2
  if cmd == "compose" then
    let impl::proof::chain := inputs | IO.eprintln usage; return 2
    try
      let result := YutaLang.Symbolic.compose (← IO.FS.readFile file)
        (← IO.FS.readFile impl) (← IO.FS.readFile proof) chain
      match result with
      | .error e => IO.eprintln e; return 1
      | .ok src => IO.print src; return 0
    catch e =>
      IO.eprintln e
      return 1
  if cmd == "replay" then
    let lib::impl::proof::rest := inputs | IO.eprintln usage; return 2
    try
      let t := YutaLang.Replay.prepare (← IO.FS.readFile file) (← YutaLang.Replay.readLibrary lib)
      let code ← IO.FS.readFile impl
      let cert ← IO.FS.readFile proof
      let result := t.bind fun task => do
        let project ← YutaLang.Replay.verify task code cert
        match rest with
        | [] => return s!"verified {task.target.owner} on {task.dom.values.size} inputs"
        | [x] => YutaLang.Rows.invoke 256 65536 project task.target.sig.fn x
        | _ => throw usage
      match result with
      | .error e => IO.eprintln e; return 1
      | .ok value => IO.println value; return 0
    catch e =>
      IO.eprintln e
      return 1
  if cmd == "verify" then
    let impl::options := inputs | IO.eprintln usage; return 2
    let (proof,rest) ← match options with
      | [] => pure (none,[])
      | ["--run",name,input] => pure (none,[name,input])
      | ["--run"] | ["--run",_] => IO.eprintln usage; return 2
      | path::rest => do
        unless rest.isEmpty || rest.length == 2 do IO.eprintln usage; return 2
        pure (some path,rest)
    try
      let spec ← IO.FS.readFile file
      let code ← IO.FS.readFile impl
      let cert ← proof.mapM IO.FS.readFile
      if YutaLang.Model.recognizes spec then
        let some proof := cert | IO.eprintln "model proof required"; return 3
        return ← YutaLang.Model.verify spec code proof rest (specPath := file)
      match UK35.Bridge.checkSource spec code cert with
      | .error e => IO.eprintln e; return 1
      | .ok (.pending s i pending) =>
        let (json,status) := YutaLang.Laws.diagnostics s i pending
        IO.println json.compress
        return status
      | .ok (.verified p) =>
        if rest.isEmpty then
          IO.println s!"verified Spec.{p.spec} Impl.{p.impl}"
          return 0
        let [name,input] := rest | IO.eprintln usage; return 2
        match (UK4.prepare p name).bind (fun op => UK4.Agreement.direct op input) with
        | .error e => IO.eprintln e; return 1
        | .ok value => IO.println value; return 0
    catch e =>
      IO.eprintln e
      return 1
  if let "--impl"::impl::rest := inputs then
    unless cmd == "run" || (cmd == "check" && rest.isEmpty) do
      IO.eprintln usage
      return 2
    try
      match YutaLang.Laws.processImpl cmd (← IO.FS.readFile file) (← IO.FS.readFile impl) rest with
      | .error e => IO.eprintln e; return 1
      | .ok result => IO.println result; return 0
    catch e =>
      IO.eprintln e
      return 1
  if file.endsWith ".yutap" then
    unless cmd == "run" || ((cmd == "check" || cmd == "build") && inputs.isEmpty) do
      IO.eprintln usage
      return 2
    return ← YutaRun.Project.run cmd file inputs
  unless cmd == "run" || ((cmd == "check" || cmd == "build") && inputs.isEmpty) do
    IO.eprintln usage
    return 2
  try
    let src ← IO.FS.readFile file
    let result :=
      if YutaLang.Rows.recognizes src then
        (YutaLang.Rows.parseRows src).bind fun f => YutaLang.Thread.process cmd f inputs
      else if cmd == "build" then .error "build requires a .yutap or an inductive Spec"
      else if cmd == "check" then verify src |>.map (fun p => s!"checked {p.label}")
      else evaluate src inputs
    match result with
    | .ok output => IO.println output; return 0
    | .error msg => IO.eprintln s!"{file}: {msg}"; return 1
  catch err =>
    IO.eprintln s!"{file}: {err}"
    return 1
