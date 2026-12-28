import Lean
import research.PrinciplesClosureLayer

open Lean
-- Only dependencies of definitions and types matter, not proofs of agreement.
private partial def visitLaw (env : Environment) (ban : NameSet)
    (seen : NameSet) (path : List Name) (n : Name) : Except String NameSet := do
  if ban.contains n || n.getRoot == `Surface || n.getRoot == `M1 then
    throw s!"unexpected dependency {(n :: path).reverse}"
  if seen.contains n then return seen
  let mut seen := seen.insert n
  let some c := env.find? n | throw s!"unknown dependency {n}"
  let deps := if c.isTheorem then c.type.getUsedConstantsAsSet else c.getUsedConstantsAsSet
  for dep in deps do
    seen ← visitLaw env ban seen (n :: path) dep
  if let .inductInfo i := c then
    for ctor in i.ctors do
      seen ← visitLaw env ban seen (n :: path) ctor
  return seen

open Yuta.Closure in
run_cmd do
  let env ← getEnv
  let ban := NameSet.ofList [
    ``UK3.Red,``UK3.Star,``UK3.Par,``UK3.Join,``Param.Types,``Param.Insts,``Param.Arms,
    ``OneContext.Admit,``OneContext.Branches,``OneContext.Hands,``OneContext.Copyable,
    ``OneContext.TermOK,``OneContext.Built,``OneContext.ItemOK,`UK2.infer,`UK2.compute]
  for n in [``Holds] do
    match visitLaw env ban {} [] n with
    | .error msg => throwError msg
    | .ok deps =>
      for expected in [``Layer.ty_forward,``Layer.use_redex,``Layer.step_fire,``Connect.family,``Layer.ok_term] do
        unless deps.contains expected do throwError "missing dependency {expected}"
  if let .ok _ := visitLaw env ban {} [] ``OneContext.TermOK.typed then
    throwError "negative control failed to detect original rule in TermOK.typed"
