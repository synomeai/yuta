import YutaRun.Package

open YutaRun YutaRun.Host System

private def step (program : Program) (path : FilePath) (request : Ticket)
    (grant : Bool) (value : UInt8) : IO Receipt := do
  let before ← readStore path
  unless request == before.tag do throw (IO.userError "wrong world, key or generation")
  let ⟨receipt,_⟩ ← requireOK (execute program grant value before.cells)
  if grant then
    let after : Store := ⟨{request with generation := request.generation + 1},receipt.cells⟩
    let staged : FilePath := path.toString ++ ".pending"
    if ← staged.pathExists then throw (IO.userError "pending write exists")
    create staged (encode after)
    let _ ← requireOK (observe before request grant value (← readStore staged))
    IO.FS.rename staged path
  let verified ← requireOK (observe before request grant value (← readStore path))
  IO.println s!"{if grant then "granted" else "denied"} spare={receipt.spare} {encode verified.val |>.trimAscii}"
  return receipt

def main (args : List String) : IO Unit := do
  match args with
  | ["pack",src,dst] => pack src dst
  | ["init",path,w,k,g,l,r] =>
    if ← (FilePath.mk path).pathExists then throw (IO.userError "store already exists")
    create path (encode ⟨← tag w k g,← byte l,← byte r⟩)
  | ["run",dir,path,w,k,g,action,v] =>
    let program ← receive dir
    let t ← tag w k g
    let value ← byte v
    match action with
    | "grant" => discard <| step program path t true value
    | "deny" => discard <| step program path t false value
    | "retry" =>
      let back ← step program path t false value
      discard <| step program path t true back.spare
    | _ => throw (IO.userError "expected grant, deny or retry")
  | _ => throw (IO.userError "pack SRC DST | init FILE WORLD KEY GEN LEFT RIGHT | run DIR FILE WORLD KEY GEN grant|deny|retry VALUE")
