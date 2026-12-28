import Yuta.Surface.WindowPrint
import Yuta.Surface.WindowDeny

namespace Surface.Window

def check (all : List Module) (p : Proposal) : Err (Filled build all) := do
  let more ← reparse "window" p.source
  let program := (← (all ++ more).mapM fun m => reparse m.name m.text).flatten
  let checked := release (← certify build program)
  if kept : kept all more program then return {more,program,checked,kept}
  throw "window changed the input"

inductive Answer (all : List Module) where
  | yes (proposal : Proposal) (answer : Filled build all)
  | no (answer : Filled build all) (empty : answer.checked.world.env.kernel.ProvesEmpty)
  | limit
  | outside (reason : String)
  | unsupported (reason : String)

private def solve (p : Problem) : Work (Except String Proposal) := do
  let domains := p.window.map fun w => (p.sensor w).values
  let n := domains.foldl (fun n vs => n * vs.length) 1
  if n > 1024 then throw "work limit"
  let vs := domains.foldr (fun xs rest => xs.flatMap fun x => rest.map (x::·)) [[]]
  let (chosen,dead) ← solution p vs
  if let some t := chosen then return .ok (← emit p t true)
  if !p.starts.any Column.transition then
    throw ("no nonempty model for " ++ ", ".intercalate (p.i.laws.map FnDecl.name) ++
      ", a closed proof of Never needs a starting value")
  if n > 128 then throw "work limit"
  let some (source,_) := (deny p dead).run (4000,[]) | throw "work limit"
  return .error source

private def attempt (all : List Module) (p : Problem) : Err (Answer all) := do
  if let some proposal := direct p then
    if let .ok a := check all proposal then return .yes proposal a
  match (← (solve p).run {}).1 with
  | .ok proposal => return .yes proposal (← check all proposal)
  | .error source =>
    let proof ← check all {source}
    let some ⟨empty⟩ := proof.checked.world.env.kernel.emptyLaw? "Contradiction.no" | throw "no empty law"
    return .no proof empty

def search (all : List Module) (w : World) : Answer all := Id.run do
  let some i := input all | return .outside (outside all)
  let reason := outside all
  if reason.contains "equates hidden" || reason.contains "recursive visible" then return .outside reason
  let result := normalize ⟨i,w⟩ >>= attempt all
  match result with
  | .ok answer => return answer
  | .error why =>
    if why.endsWith "work limit" then return .limit
    let laws := i.laws.filter fun l => !why.startsWith (l.name ++ ":") &&
      i.ops.any fun op => why.startsWith (op.name ++ ":") && (Item.fn l).refs.contains op.name
    let context := if laws.isEmpty then "" else ", ".intercalate (laws.map FnDecl.name) ++ ": "
    return .unsupported (context ++ why)

end Surface.Window
