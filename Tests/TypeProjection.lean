import Lean
import Yuta.Kernel_AcceptanceReconstruction

namespace Yuta.Foundation
open Lean

-- The shared inductive exposes all constructors to a syntactic dependency walk.
-- Audit the independent presentation of precisely the allowed projection.
def typeProjection := Schema.Ty Yuta.Metatheory.Join
theorem typeProjection_eq : typeProjection = Yuta.Typing.Types := typing

-- Only dependencies of definitions and types matter, not proofs of agreement.
private partial def visitLaw (env : Environment) (ban : NameSet)
    (seen : NameSet) (path : List Name) (n : Name) : Except String NameSet := do
  if ban.contains n || n.getRoot == `Surface || (`Yuta.Decision).isPrefixOf n then
    throw s!"unexpected dependency {(n :: path).reverse}"
  if seen.contains n then return seen
  let mut seen := seen.insert n
  if n == ``Yuta.Typing.Types then return ← visitLaw env ban seen (n :: path) ``typeProjection
  let some c := env.find? n | throw s!"unknown dependency {n}"
  let deps := if c.isTheorem then c.type.getUsedConstantsAsSet else c.getUsedConstantsAsSet
  for dep in deps do
    seen ← visitLaw env ban seen (n :: path) dep
  if let .inductInfo i := c then
    for ctor in i.ctors do
      seen ← visitLaw env ban seen (n :: path) ctor
  return seen

/-- Every root must reach all witnesses. Each negative control must fail
on its own, with a fresh visited set. The ban is tested before projection. -/
def audit (roots required forbidden controls : List Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let visit := visitLaw env (NameSet.ofList forbidden) {} []
  for root in roots do
    match visit root with
    | .error msg => throwError msg
    | .ok deps =>
      for n in required do
        unless deps.contains n do throwError "{root} is missing dependency {n}"
  for bad in controls do
    if let .ok _ := visit bad then throwError "missed negative control {bad}"

def auditUsage (roots required forbidden controls : List Name) : Elab.Command.CommandElabM Unit :=
  audit roots ([``Schema.Ty.app, ``Schema.Ty.conv] ++ required)
    (forbidden ++ [
      -- Grant exposes Q, but the counted route must not use its arithmetic.
      ``YutaUsage.instAddQ, ``YutaUsage.instMulQ, ``YutaUsage.Grade, ``YutaUsage.D, ``YutaUsage.Fits,
      ``YutaUsage.Grant.low, ``YutaUsage.Grant.weight, ``Yuta.Term.descentCost, ``Yuta.Term.cost, ``Yuta.Term.charge,
      ``Yuta.Term.Uses, ``Yuta.Metatheory.Capture, ``Yuta.Admission.spent, ``Yuta.Typing.Budget, ``Yuta.Typing.Reusable,
      ``Yuta.Typing.Derivation, ``Yuta.Typing.Claim,
      ``Yuta.Admission.Admit, ``Yuta.Admission.Hands, ``Yuta.Admission.Branches, ``Yuta.Admission.TermOK,
      ``Yuta.Admission.ItemOK, ``Yuta.Admission.Built,`Yuta.Term.compute,`Yuta.Term.infer])
    (controls ++ [``Yuta.Typing.Derivation.useVar, ``Yuta.Metatheory.plus, ``Yuta.Admission.TermOK.admit])

end Yuta.Foundation
