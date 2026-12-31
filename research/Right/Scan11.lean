import Tests.SourceMeaning
import research.Right.Raw11

namespace Right.Scan11
open Surface Surface.Reread Yuta.Term

def audit (w : World) : IO Unit := do
  let defs := running w
  let d := w.env.kernel
  let value := fun t => d.module.known.place (d.entry t)
  let mut names := 0
  let mut changed := 0
  for g in w.env.globals do
    let .definition t := g.source | continue
    names := names + 1
    unless (checkEntry d t g.binding.ty).val do throw (IO.userError s!"original {g.name}")
    if value (.global g.name) != value t then
      changed := changed+1
      if changed == 1 then IO.println s!"body differs {g.name}"
  let mut errors := 0
  for (key,t) in defs do
    let some e := w.env.globals.find? (·.name == key) | throw (IO.userError "missing")
    unless Raw11.test w.env.kernel t e.binding.ty do throw (IO.userError s!"unplaced failure {key}")
    let probe : E Unit := do
      let actual := (← Yuta.Term.infer w.env 500 false [] t).ty
      unless (← compute actual) == (← compute e.binding.ty) do
        throw s!"{w.print [] actual} expected {w.print [] e.binding.ty}"
    if let .error msg := probe then
      if errors < 5 then IO.println s!"{key} {msg.take 180}"
      errors := errors+1
  IO.println s!"{defs.length} definitions, {errors} raw failures, {names} originals, {changed} unequal"

def run (ps : List String) : IO Unit := do
  let ms ← Tests.SourceMeaning.read ps
  let b ← IO.ofExcept (Surface.build ms)
  IO.println s!"{ps}"
  IO.ofExcept (everything ms b)
  let checkWorld := fun (label : String) (w : World) => do
    IO.print s!"{label} "
    audit w
    unless (Typed11.checkAll w).isSome do
      throw (IO.userError "missing kernel derivation")
  checkWorld "built" b.core
  for ((_,_,src),_) in b.substitutions do checkWorld "part" src
  for (_,w) in b.generics do checkWorld "trial" w
end Right.Scan11
def main (args : List String) : IO Unit := do
  if args.isEmpty then
    for ps in Tests.SourceMeaning.programs do Right.Scan11.run ps
  else Right.Scan11.run args
