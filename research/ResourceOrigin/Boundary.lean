import Lean
import research.ResourceOrigin.Judgment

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

open Yuta in
run_cmd do
  let env ← getEnv
  let ban := NameSet.ofList [
    ``YutaUsage.Q,``YutaUsage.Grade,``YutaUsage.D,``YutaUsage.Fits,
    ``YutaUsage.Mode.low,``YutaUsage.Mode.weight,``UK2.descentCost,``UK2.cost,``UK2.charge,
    ``UK2.Uses,``UK3.Capture,``OneContext.spent,``Param.Budget,``Param.Reusable,
    ``OneContext.Admit,``OneContext.Hands,``OneContext.Branches,``OneContext.TermOK,
    ``OneContext.ItemOK,``OneContext.Built,`UK2.compute,`UK2.infer]
  for n in [``Rebuilt.Valid,``Rebuilt.Module] do
    match visitLaw env ban {} [] n with
    | .error msg => throwError msg
    | .ok deps =>
      for expected in [``Rebuilt.Route.redex,``Rebuilt.Route.elim,``Origin.plug,
          ``Origin.permits,``Origin.spend,``OneContext.Copyable] do
        unless deps.contains expected do throwError "missing dependency {expected}"
  for bad in [``Origin.forget,``UK3.plus,``OneContext.TermOK.admit] do
    if let .ok _ := visitLaw env ban {} [] bad then
      throwError "missed negative control {bad}"
