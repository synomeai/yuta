import YutaLang.Resolve
import YutaLink.Component

namespace YutaLang
open YutaCore YutaUsage YutaLink ModuleBoundary

-- The output contract is self-contained in B0. Inputs are visible in the
-- bodies only, by their public slot names. No private definition is imported.
def realize (fuel : Nat) (input : OpenSpec) (out : Package) (selected : List String) :
    E (Component (publicFace input.client) (publicFace out.spec.client)) := do
  let g := out.spec.tel
  let h := input.tel
  unique "import or output" (h.names ++ g.names ++ out.spec.defs.map Prod.fst)
  let bs ← bindings out selected h.names h.n
  let mut done : List (Fin g.n × Term h.n) := []
  for i in (List.finRange g.n).reverse do
    let src := (bs i).source
    for j in List.finRange g.n do
      if mentions src (Fin.castAdd h.n j) then
        unless canExpand (modes g.ctx i) (modes g.ctx j) do
          throw s!"linearImport: {(g.slots i).name} cannot expand {(g.slots j).name}"
    -- bindings rejects forward references before the dead defaults below.
    let localTerm := fun j => (done.lookup j).getD (.univ 0)
    let image := sub (Fin.addCases localTerm Term.var) src
    done := (i,image)::done
  let images ← (collect (F := fun _ : Fin g.n => Term h.n) fun i =>
    match done.lookup i with
    | some t => .ok t
    | none => .error (.missing i.val)).mapError reprStr
  (ModuleBoundary.certify fuel (publicFace input.client) (publicFace out.spec.client) images).mapError reprStr

-- Retain the abstract contract and the checked mapping, never a selected
-- input provider. Binding a provider cannot change the consumer proof.
structure CheckedModule where
  input : OpenSpec
  output : OpenSpec
  mapping : Component (publicFace input.client) (publicFace output.client)

def prepareOpen (fuel : Nat) (blocks : List Block) (inputName outputName : String)
    (selected : List String) : E CheckedModule := do
  if inputName == outputName then throw "cyclic contract"
  let localBlocks := blocks.filter fun
    | .provider p => p.target != inputName
    | _ => true
  let input ← load fuel localBlocks inputName
  let out ← load fuel localBlocks outputName
  return ⟨input.spec,out.spec,← realize fuel input.spec out selected⟩

def CheckedModule.entry (c : CheckedModule) : Client c.input.tel.n :=
  let m := c.mapping
  let x := c.output.client
  ⟨c.input.client.contract, sub m.term x.entry, sub m.term x.expected, x.plan.replace m.plan,
    (Requirement.fill m (a := x.expected) (t := x.entry) x.solution).property⟩

-- Only provider blocks are accepted here. Their signatures and names are
-- resolved against the very same interface that was used at prepareOpen.
def CheckedModule.bind (c : CheckedModule) (fuel : Nat) (ps : List Provider)
    (selected : List String) (alloc : Allocation := fun _ => none) : E Output := do
  unique "block" (c.input.name :: c.output.name :: ps.map (·.name))
  for p in ps do
    unless p.target == c.input.name do throw s!"wrong contract: {p.label}"
  validateProviders ps
  assemble fuel ⟨{c.input with client := c.entry},ps⟩ selected alloc

end YutaLang
