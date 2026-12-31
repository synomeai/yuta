import Lean
import research.AcceptanceReconstruction

open Lean
-- Only dependencies of definitions and types matter, not proofs of agreement.
private partial def visitBasis (env : Environment) (ban : NameSet)
    (seen : NameSet) (path : List Name) (n : Name) : Except String NameSet := do
  if ban.contains n || n.getRoot == `Surface || (`Yuta.Decision).isPrefixOf n then
    throw s!"unexpected dependency {(n :: path).reverse}"
  if seen.contains n then return seen
  let mut seen := seen.insert n
  let some c := env.find? n | throw s!"unknown dependency {n}"
  let deps := if c.isTheorem then c.type.getUsedConstantsAsSet else c.getUsedConstantsAsSet
  for dep in deps do
    seen ← visitBasis env ban seen (n :: path) dep
  if let .inductInfo i := c then
    for ctor in i.ctors do
      seen ← visitBasis env ban seen (n :: path) ctor
  return seen

open Yuta.Foundation in
run_cmd do
  let env ← getEnv
  let ban := NameSet.ofList [
    ``Yuta.Metatheory.Red,``Yuta.Metatheory.Star,``Yuta.Metatheory.Par,``Yuta.Metatheory.Join,``Yuta.Typing.Derivation,``Yuta.Typing.Claim,``Yuta.Typing.Types,``Yuta.Typing.Insts,``Yuta.Typing.Arms,
    ``Yuta.Admission.Admit,``Yuta.Admission.Branches,``Yuta.Admission.Hands,``Yuta.Admission.Copyable,
    ``Yuta.Admission.TermOK,``Yuta.Admission.Built,``Yuta.Admission.ItemOK,``Yuta.Term.infer,``Yuta.Term.compute]
  for n in [``Accepts,``Entries] do
    match visitBasis env ban {} [] n with
    | .error msg => throwError msg
    | .ok deps =>
      for expected in [``Schema.Ty.conv,``Schema.Use.redex,``Compute.iota,``Slot.pos18] do
        unless deps.contains expected do throwError "missing dependency {expected}"
  if let .ok _ := visitBasis env ban {} [] ``Yuta.Typing.Maps then
    throwError "negative control failed to detect Types in Maps"
