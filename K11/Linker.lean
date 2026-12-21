import K11.Environment

namespace Yuta.K11.Linker
open K10 K10.Z Std.Internal.Parsec Std.Internal.Parsec.String

abbrev Decl := Self.DeclF Mode
abbrev Goal := String × String
structure Artifact where
  term : Term 0
  code : K7.Code
  projected : executable term = some code

theorem Artifact.typed (a : Artifact) :
    ∃ ty q, Conv.Typed .nil a.term ty ∧ contracts a.term = true ∧
      (∃ u, scan .nil a.term = some (u,q)) ∧ K7.emit (K7.layout .nil) q = some a.code := by
  have h := a.projected
  cases c : Z.check a.term with
  | none => simp [executable,c] at h
  | some v =>
    obtain ⟨ty,q⟩ := v
    obtain ⟨t,k,r⟩ := checked c
    exact ⟨ty,q,t,k,r,by simpa [executable,c] using h⟩

theorem Artifact.sameCode (a b : Artifact) (same : a.term = b.term) :
    a.code = b.code := by
  have h := a.projected
  rw [same,b.projected] at h
  exact (Option.some.inj h).symm

abbrev Link := String → Except String Artifact

def parseRoles := Self.taggedWith ((kw "index" *> pure UseTree.Edge.index) <|>
  (UseTree.Edge.pass <$> Self.mode))

private structure Scope where
  defs : Defs := []
  specs : List String := []
  impls : List String := []
  proofs : Public := empty
  discharged : List Goal := []

private def addDecl (base : Bool) (s : Scope) (item : Self.Role × Decl) :
    Except String Scope := do
  let (role,d) := item
  if s.proofs.names.contains d.label || (s.defs.lookup d.label).isSome then
    throw s!"duplicate {d.label}"
  match role with
  | .spec =>
    unless base do throw "candidate cannot redefine the specification"
    let defs ← Z.add .formation s.defs d
    return {s with defs, specs := d.label :: s.specs}
  | .impl =>
    -- No proof names are in scope here. Use the same closed body for
    -- execution and for transparent references from subsequent proofs.
    let e ← compileWith s.defs empty d
    unless e.code.isSome do throw "implementation has no projection"
    let t ← Z.lower s.defs [] 0 d.body
    return {s with defs := (d.label,t)::s.defs, impls := d.label::s.impls}
  | .proof =>
    -- The public telescope retains the checked type but drops the body.
    let e ← compileWith s.defs s.proofs d
    unless e.code.isSome do throw "expected proof term"
    let mut goals := s.discharged
    if let .app (.ref law) (.ref target) := d.ty then
      if s.specs.contains law && s.impls.contains target then
        goals := (law,target)::goals
    return {s with proofs := extend s.proofs e, discharged := goals}

private def read (base : Bool) (s : Scope) (src : String) : Except String Scope := do
  let items ← parseRoles.run src
  items.foldlM (fun acc item =>
    (addDecl base acc item).mapError fun msg => s!"{item.2.label}: {msg}") s

def foundationView (src : String) : Except String (Defs × Public) := do
  let s ← read true {} src
  return (s.defs,s.proofs)

-- A component may be checked before all application obligations are closed.
-- Parse each source separately: declaration boundaries cannot cross files.
def fragment (foundation : String) (parts : List String) : Except String Unit := do
  let shared ← read true {} foundation
  let _ ← parts.foldlM (read false) shared
  return ()

-- Consumers supply the entry and obligations, independently of the candidate.
-- A prepared closure retains its own checked scope. No ambient cache or
-- candidate declaration can substitute a different specification.
def prepare (base entry : String) (required : List Goal) : Except String Link := do
  let shared ← read true {} base
  unless required.any (fun p => p.2 == entry) do throw "entry has no obligation"
  for (law,_) in required do
    unless shared.specs.contains law do throw s!"unknown specification {law}"
  return fun candidate => do
    let s ← read false shared candidate
    for goal in required do
      unless s.discharged.contains goal do throw s!"missing {goal.1}({goal.2})"
    let some t := s.defs.lookup entry | throw "missing entry"
    match h : executable t with
    | none => throw "entry projection failed"
    | some code => return ⟨t,code,h⟩

end Yuta.K11.Linker
