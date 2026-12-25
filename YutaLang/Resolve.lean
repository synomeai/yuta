import YutaLang.Lower

namespace YutaLang
open YutaCore YutaUsage YutaLink

def Provider.label (p : Provider) :=
  (if p.role == .impl then "Impl." else "Proof.") ++ p.name

structure Package where
  spec : OpenSpec
  providers : List Provider

def validateProviders (ps : List Provider) : E Unit := do
  for p in ps do
    unique "fn" (p.bodies.map (·.name))
    unique "for" p.uses
    if p.bodies.isEmpty then throw s!"empty {p.label}"
    for x in p.uses do
      unless ps.any (fun q => q.label == x && q.target == p.target) do
        throw s!"unknown {x} for Spec.{p.target}"

def load (fuel : Nat) (blocks : List Block) (target : String) : E Package := do
  let specs := blocks.filterMap fun | .spec x fs => some (x,fs) | _ => none
  let ps := blocks.filterMap fun | .provider p => some p | _ => none
  unique "block" (specs.map Prod.fst ++ ps.map (·.name))
  let some fs := specs.lookup target | throw s!"unknown Spec.{target}"
  let spec ← prepareSpec fuel target fs
  for p in ps do
    unless (specs.lookup p.target).isSome do throw s!"unknown Spec.{p.target}"
  validateProviders ps
  return ⟨spec,ps⟩

-- A local label, not a content digest or persistent identity.
def revision (p : Provider) (field : String) : Nat :=
  (p.label ++ "." ++ field).toList.foldl (fun n c => n * 1114112 + c.toNat) 1

-- Resolve local edges before expansion; trailing variables are the public
-- imports, never the chosen providers' bodies.
structure Binding (n m : Nat) where
  provider : Provider
  source : Term (n+m)

def bindings (pkg : Package) (selected : List String) (inputs : List String)
    (m : Nat) : E (Fin pkg.spec.tel.n → Binding pkg.spec.tel.n m) := do
  unless inputs.length == m do throw "invalid input scope"
  let g := pkg.spec.tel
  unique "selection" selected
  let ps ← selected.mapM fun x => do
    let some p := pkg.providers.find? (fun p => p.label == x) | throw s!"unknown {x}"
    unless p.target == pkg.spec.name do throw s!"wrong contract: {x}"
    for y in p.uses do
      unless selected.contains y do throw s!"{x} needs {y}"
    for b in p.bodies do
      unless g.names.contains b.name do throw s!"extra fn {b.name}"
    return p
  let mut done : List (Fin g.n × Binding g.n m) := []
  let mut edges : List (String × String) := []
  for i in (List.finRange g.n).reverse do
    let s := g.slots i
    let found := ps.flatMap fun p => p.bodies.filterMap fun b =>
      if b.name == s.name then some (p,b) else none
    let [(p,b)] := found | throw s!"expected exactly one provider for {s.name}"
    let evidence := s.mode == .pass .erased || s.mode == .pass .ghostReuse
    unless evidence == (p.role == .proof) do throw s!"wrong role for {s.name}"
    unless b.args == s.params.map (·.name) do throw s!"parameter mismatch: {s.name}"
    let src ← lower pkg.spec.defs (g.names ++ inputs) (g.n+m) (bindParams true s.params b.value)
    let needs := fun j => mentions src (Fin.castAdd m j) || mentions (lookup g.ctx i) j
    for j in List.finRange g.n do
      if needs j then
        let some dep := done.lookup j | throw s!"forward or cyclic reference: {s.name}"
        let q := dep.provider
        if p.name != q.name then
          unless p.uses.contains q.label do
            throw s!"undeclared dependency: {p.label} needs {q.label}"
          edges := (p.name,q.label)::edges
    done := (i,⟨p,src⟩)::done
  for p in ps do
    for x in p.uses do
      unless edges.contains (p.name,x) do throw s!"unused dependency {x}"
  (collect (F := fun _ : Fin g.n => Binding g.n m) fun i =>
    match done.lookup i with
    | some b => .ok b
    | none => .error (.missing i.val)).mapError fun e => reprStr e

def resolve (pkg : Package) (selected : List String) : E (Table pkg.spec.tel.n) := do
  let bs ← bindings pkg selected [] 0
  let g := pkg.spec.tel
  let mut done : List (Fin g.n × Decl g.n) := []
  for i in (List.finRange g.n).reverse do
    let src : Term g.n := (bs i).source
    let needs := fun j => mentions src j || mentions (lookup g.ctx i) j
    let prev := fun j => (done.lookup j).map (·.stamp)
    let pins := fun j => if needs j then prev j else none
    -- Later slots cannot occur (checked above and audited independently by A3).
    let img := sub (fun j => ((prev j).map Stamp.image).getD (.univ 0)) src
    let d : Decl g.n := ⟨⟨revision (bs i).provider (g.slots i).name,img⟩,src,pins⟩
    done := (i,d)::done
  (collect (F := fun _ : Fin g.n => Decl g.n) fun i =>
    match done.lookup i with
    | some d => .ok d
    | none => .error (.missing i.val)).mapError fun e => reprStr e

structure Output where
  term : Term 0
  ty : Term 0
  plan : Plan 0
  accepted : Accepted .nil term ty plan

def assemble (fuel : Nat) (pkg : Package) (selected : List String)
    (alloc : Allocation := fun _ => none) : E Output := do
  let ds ← resolve pkg selected
  let slots := List.finRange pkg.spec.tel.n
  let rev := fun i => (ds i).stamp.revision
  unless (slots.map rev).Nodup do throw "duplicate revision"
  let env := fun r => (slots.find? (fun i => rev i == r)).map ds
  let p ← (link fuel pkg.spec.client env (fun i => some (rev i)) alloc).mapError reprStr
  return ⟨p.entry,p.expected,p.plan,p.sound⟩

end YutaLang
