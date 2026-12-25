import YutaLang.Derivation
import Std.Data.HashMap.Basic

/-! Replay of universally quantified constructor equations. No generator import. -/
namespace YutaLang.Laws
open Rows Std.Internal.Parsec Std.Internal.Parsec.String

structure Law where
  name : String
  fn : String
  lhs : Node
  rhs : Node
  guardNe : Option (String × String)

structure Contract where
  owner : String
  types : List DataDecl
  sigs : List Signature
  laws : List Law

structure Step where
  whole : Bool
  input : Node

structure Evidence where
  law : String
  steps : List Step

private def lawP : Parser Law := do
  kw "law"
  let name ← nameP
  sym ":"
  let fn ← nameP
  sym "("
  let lhs ← nodeP
  sym ")"
  sym "="
  let rhs ← nodeP
  let guardNe ← optional (do
    kw "when"
    let x ← nameP
    sym "!="
    let y ← nameP
    return (x,y))
  sym ";"
  return ⟨name,fn,lhs,rhs,guardNe⟩

def readSpec (src : String) : E Contract := (ws *> specP <* eof).run src
where
  specP : Parser Contract := do
    let owner ← header
    let ds ← many dataP
    let ss ← many signatureP
    let ls ← many lawP
    sym "}"
    return ⟨owner,ds.toList,ss.toList,ls.toList⟩

def implWith (rhs : Parser Node) (s : Contract) : Parser File := do
  kw "Impl"
  let impl ← nameP
  sym ":"
  kw "Spec"
  sym "."
  unless (← nameP) == s.owner do fail "wrong specification"
  implementation rhs s.owner impl s.types s.sigs

def implP := implWith nodeP

private def stepP : Parser Step := do
  let whole ← (kw "whole" *> pure true) <|> (kw "fields" *> pure false)
  let x ← nodeP
  sym ";"
  return ⟨whole,x⟩

private def evidenceP : Parser Evidence := do
  kw "fn"
  let x ← nameP
  sym "{"
  let steps ← many stepP
  sym "}"
  return ⟨x,steps.toList⟩

private def proofP (f : File) : Parser (List Evidence) := do
  kw "Proof"
  let _ ← nameP
  sym ":"
  kw "Spec"
  sym "."
  unless (← nameP) == f.spec do fail "wrong proof specification"
  kw "for"
  kw "Impl"
  sym "."
  unless (← nameP) == f.impl do fail "wrong proof provider"
  sym "{"
  let es ← many evidenceP
  sym "}"
  return es.toList

-- Free pattern variables are universally quantified at their field types.
partial def variables (names : List String) (k : Key) :
    Node → E (List (String × Key))
  | .call x xs => do
    let i := k.root.ctors.idxOf x
    if h : i < k.root.decl.shape.rows.length then
      let fields ← k.fields ⟨i,h⟩
      unless fields.length == xs.length do throw s!"wrong arity for {x}"
      return (← (fields.zip xs).mapM fun (field,t) => variables names field t).flatten
    unless xs.isEmpty && !names.contains x && x != "_" && x.toList.head?.any Char.isLower do
      throw s!"invalid pattern variable or constructor {x}"
    return [(x,k)]

private partial def checkRhs (vars : List (String × Key)) (k : Key) : Node → E Unit
  | .call x xs => do
    if let some a := vars.lookup x then
      unless a = k ∧ xs.isEmpty = true do throw s!"wrong field type {x}"
      return
    let i := k.root.ctors.idxOf x
    if h : i < k.root.decl.shape.rows.length then
      let types ← k.fields ⟨i,h⟩
      unless types.length == xs.length do throw s!"wrong arity for {x}"
      for (ty,t) in types.zip xs do checkRhs vars ty t
    else throw s!"unknown field or incorrect constructor {x}"

def goals (s : Contract) : E (List Goal) := do
  let fs ← s.types.foldlM (fun fs dt => do return fs ++ [← declareIn fs dt]) []
  let names := fs.flatMap Family.names ++ s.sigs.map (·.fn)
  unique "declaration" ("_"::names)
  unique "law" (s.laws.map (·.name))
  if s.sigs.isEmpty then throw "no operations"
  for sig in s.sigs do
    unless s.laws.any (·.fn == sig.fn) do throw s!"unresolved operation {sig.fn}"
  let mut result := []
  for l in s.laws do
    let some sig := s.sigs.find? (·.fn == l.fn) | throw s!"unknown operation {l.fn}"
    let a ← key s.owner fs sig.input
    let b ← key s.owner fs sig.output
    let .call head _ := l.lhs
    unless a.root.ctors.contains head do throw s!"{l.name}: constructor pattern required"
    let vs ← variables names a l.lhs
    let ns := vs.map Prod.fst
    unique "quantified variable" ns
    checkRhs vs b l.rhs
    if let some (x,_) := l.guardNe then
      unless ns.contains x do throw s!"unknown guard variable {x}"
    -- Split a finite field if a guard observes it, or if constructing the
    -- result would otherwise silently discard a linear input.
    let mut pending : List Goal := [⟨l.name,l.fn,l.lhs,l.rhs,ns⟩]
    for (x,k) in vs do
      let excluded := l.guardNe.bind fun (v,c) => if v == x then some c else none
      let unused := replace (.call x []) (.call "_" []) l.rhs == l.rhs
      if excluded.isSome || unused then
        unless k.root.decl.shape.rows.all List.isEmpty do
          throw s!"{l.name}: unresolved linear field {x}, only finite enumerations can split"
        if let some c := excluded then
          unless k.root.ctors.contains c do throw s!"unknown guard constructor {c}"
        let choices := k.root.ctors.filter (fun v => some v != excluded)
        if choices.isEmpty then throw s!"{l.name}: vacuous guard"
        if pending.length * choices.length > 4096 then
          throw s!"{l.name}: unresolved (case split budget exhausted)"
        pending := pending.flatMap fun g => choices.map fun v =>
          let sub := replace (.call x []) (.call v [])
          {g with input := sub g.input, output := sub g.output, vars := g.vars.erase x}
    result := pending.reverse ++ result
  return result.reverse

-- A closed constructor pattern has a unique tree of constructor names and
-- binder positions. Identifiers cannot contain the delimiters or '#'.
-- This is a local lookup key only, never a replacement for typed replay.
private partial def shape (names : List String) : Node → String
  | .call x xs =>
    if xs.isEmpty && !names.contains x then "#"
    else x ++ "(" ++ String.intercalate "," (xs.map (shape names)) ++ ")"

private partial def binders (names : List String) : Node → List String
  | .call x xs =>
    if xs.isEmpty && !names.contains x then [x]
    else xs.flatMap (binders names)

-- Consume entries once. Never resolve an overlap by choosing the first row.
def pairBy (err : String) (as : List α) (bs : List β)
    (ka : α → String) (kb : β → String) : E (List (α × β)) := do
  let mut index : Std.HashMap String β := {}
  for b in bs do
    let k := kb b
    if index.contains k then throw s!"{err}: duplicate {k}"
    index := index.insert k b
  let mut out := []
  for a in as do
    let k := ka a
    let some b := index[k]? | throw s!"{err}: unmatched {k}"
    index := index.erase k
    out := (a,b) :: out
  unless index.isEmpty do throw s!"{err}: unused entries"
  return out.reverse

-- Simultaneous substitution: a permutation such as x ↦ y, y ↦ x must
-- never be implemented as two sequential textual replacements.
private partial def renameLeaves (env : List (String × String)) : Node → Node
  | .call x [] => .call ((env.lookup x).getD x) []
  | .call c xs => .call c (xs.map (renameLeaves env))

-- Preserve the original goal for certificates. Only expression synthesis
-- and replay use the implementation's local names.
def align (names : List String) (arg : String) (arms : List Arm)
    (items : List (Goal × α)) : E (List (Arm × Goal × Goal × α)) := do
  let pairs ← pairBy "uncovered branch" arms items
    (fun a => shape names (.call a.name a.patterns)) (fun item => shape names item.1.input)
  pairs.mapM fun (arm,g,data) => do
    let xs := binders names (.call arm.name arm.patterns)
    unless xs.length == g.vars.length do throw "wrong binder count"
    if xs.contains arg then throw "field shadows input"
    if xs.contains "_" then
      unless xs.all (· == "_") do throw "mixed whole and field binders"
      -- Hidden binders are inaccessible to the arm, even if the argument
      -- happens to have the same spelling as a variable in the law.
      let fresh := g.vars.map fun x => "#" ++ x
      let env := g.vars.zip fresh
      return (arm,g,{g with vars := fresh, input := renameLeaves env g.input,
                            output := renameLeaves env g.output},data)
    unique "field binder" xs
    let env := g.vars.zip xs
    return (arm,g,{g with vars := xs, input := renameLeaves env g.input,
                          output := renameLeaves env g.output},data)

-- Each certificate reduces an actual arm on a symbolic input. Whole
-- input aliases are expanded before comparing the two constructor trees.
def replay (g : Goal) (arg : String) (whole : Bool) (arm : Arm) : E Unit := do
  let pat := Node.call arm.name arm.patterns
  let expected := if whole then
      g.vars.foldl (fun t x => replace (.call x []) (.call "_" []) t) g.input
    else g.input
  unless pat == expected do throw "proof does not match branch"
  if g.vars.contains arg then throw "input aliases a quantified variable"
  let body := replace (.call arg []) g.input arm.body
  unless (arm.body != body) == whole do throw "wrong evidence for linear binding"
  unless body == g.output do throw "symbolic result violates law"

def coverage (s : Contract) (sig : Signature) (gs : List Goal)
    (fs : List Rows.Family) : E Unit := do
  -- Check the proposed partition independently of the path proofs.
  -- Reconstructing each input checks coverage, overlap and linearity.
  let arms := gs.map fun g =>
    let .call x xs := g.input
    (⟨x,xs,g.input⟩ : Arm)
  let avoid := fs.flatMap Family.names ++ [sig.fn] ++ gs.flatMap (·.vars)
  let some arg := (List.range (avoid.length+1)).map (fun i => s!"cover{i}") |>.find?
    (fun x => !avoid.contains x) | throw "no fresh binder"
  let _ ← compileProject 256 ⟨s.owner,"Coverage",s.types,[{sig with output := sig.input}],
    [⟨sig.fn,arg,.branches .inspect arms⟩],[]⟩
  return ()

-- Typecheck a split implementation while its proof is still pending.
-- A successful result never creates a proof or a verified library.
def processImpl (cmd spec impl : String) (args : List String) : E String := do
  let s ← readSpec spec
  let _ ← goals s
  let f ← (ws *> implP s <* eof).run impl
  let result ← Rows.process cmd f args
  return if cmd == "check" then result ++ " (laws unverified)" else result

def discharge (op : Equation.Op) (whole : Bool) (g : Goal) : E Unit := do
  let _ ← Derivation.requireMode (← Derivation.derive op g) whole
  return ()

private def alignSteps (s : Contract) (f : File) (gs : List Goal)
    (proof : String) : E (List (Goal × Step)) := do
  let es ← (ws *> proofP f <* eof).run proof
  let names := (s.types.flatMap fun t => t.name :: t.ctors.map fun | .call c _ => c)
    ++ s.sigs.map (·.fn)
  let proofs ← pairBy "proof must cover every law" s.laws es (·.name) (·.law)
  let mut steps := []
  for (law,e) in proofs do
    let sub := gs.filter (·.law == law.name)
    unless sub.length == e.steps.length do throw s!"{law.name}: incomplete proof"
    for step in e.steps do
      let xs := binders names step.input
      unique "proof variable" xs
      unless xs.all (fun x => x.toList.head?.any Char.isLower) do
        throw "invalid proof variable"
    let matches' ← pairBy s!"{law.name}: proof has the wrong instantiation" sub e.steps
      (fun g => shape names g.input) (fun st => shape names st.input)
    steps := matches' ++ steps
  return steps

structure Requirement where
  source : Derivation.Pending
  dom : Key
  cod : Key
  context : List (String × Key)

-- Unfinished verification cannot expose the executable project.
inductive Outcome where
  | verified (file : File) (project : Project)
  | openGoals (spec impl : String) (pending : List Requirement)

-- A second interpretation observes the same resolved bindings as replay.
-- Even an observer that stores executable stages cannot return them through
-- the pending branch. Public names are restricted by interpretProject.
inductive Along (α : Type) where
  | verified (file : File) (project : Project) (views : List (String × α))
  | openGoals (spec impl : String) (pending : List Requirement)

def verifyAlong (spec impl : String) (proof : Option String)
    (derive : Construction → List (String × α) → E α) : E (Along α) := do
  let s ← readSpec spec
  let gs ← goals s
  let f ← (ws *> implP s <* eof).run impl
  let steps ← match proof with
    | some text => do pure ((← alignSteps s f gs text).map fun (g,e) => (g,some e.whole))
    | none => pure (gs.map fun g => (g,none))
  let (project,ops) ← interpretProject (α := Equation.Op × α) 256 f fun c deps => do
    let op ← Equation.derive c (deps.map fun (n,x) => (n,x.1))
    let view ← derive c (deps.map fun (n,x) => (n,x.2))
    return (op,view)
  let names := project.families.flatMap Family.names ++ f.exports
  let mut pending := []
  -- The public partition is an obligation in its own right. A total
  -- implementation must never compensate for an omitted or overlapping law.
  for sig in s.sigs do
    let obligations := steps.filter (·.1.fn == sig.fn)
    (coverage s sig (obligations.map Prod.fst) project.families).mapError fun e =>
      s!"{sig.fn}: invalid law coverage: {e}"
    let some (op,_) := ops.lookup sig.fn | throw s!"missing operation {sig.fn}"
    for (g,mode) in obligations do
      match mode with
      | some b => (discharge op b g).mapError fun e => s!"{g.law}: {e}"
      | none =>
        let r ← Derivation.derive op g
        match Derivation.infer r with
        | .inl _ => pure ()
        | .inr problems =>
          let dom ← key s.owner project.families sig.input
          let cod ← key s.owner project.families sig.output
          for h in problems.val do
            let ctx ← variables names dom h.goal.input
            checkRhs ctx cod h.goal.output
            pending := (⟨h,dom,cod,ctx⟩ : Requirement)::pending
  if pending.isEmpty then return .verified f project (ops.map fun (n,x) => (n,x.2))
  return .openGoals f.spec f.impl pending.reverse

def verifyWith (spec impl : String) (proof : Option String) : E Outcome := do
  match ← verifyAlong spec impl proof (fun _ _ => pure ()) with
  | .verified f p _ => return .verified f p
  | .openGoals s i pending => return .openGoals s i pending

def verify (spec impl proof : String) : E (File × Project) := do
  let .verified f p ← verifyWith spec impl (some proof) | throw "unresolved explicit proof"
  return (f,p)

def verifyAuto (spec impl : String) : E Outcome := verifyWith spec impl none

end YutaLang.Laws
