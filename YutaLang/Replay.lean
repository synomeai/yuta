import research.UK4.Driver
import YutaLang.Laws

/-! Composition certificates for finite homogeneous rows. The receiver
checks the components and the linked program, without running search. -/
namespace YutaLang.Replay
open Rows
open UK35.Bridge (Project)
open Std.Internal.Parsec Std.Internal.Parsec.String

inductive Claim where
  | le (a b : Nat)
  | permutation
  deriving BEq

structure Target where
  owner : String
  source : String
  sig : Signature
  laws : List (String × Claim)

def natP : Parser Nat := do
  let n ← many1Chars (satisfy Char.isDigit)
  ws
  let some i := n.toNat? | fail "expected index"
  return i

private def claimP (fn : String) : Parser (String × Claim) := do
  kw "law"
  let name ← nameP
  sym ":"
  let perm ← (kw "permutation" *> pure true) <|> (kw "le" *> pure false)
  sym "("
  unless (← nameP) == fn do fail "wrong law target"
  let claim ← if perm then pure Claim.permutation else do
    sym ","
    let a ← natP
    sym ","
    pure (Claim.le a (← natP))
  sym ")"
  sym ";"
  return (name,claim)

def targetP : Parser Target := do
  let owner ← header
  kw "use"
  kw "Spec"
  sym "."
  let source ← nameP
  sym ";"
  let sig ← signatureP
  let laws ← many (claimP sig.fn)
  sym "}"
  return ⟨owner,source,sig,laws.toList⟩

structure Domain where
  texts : Array String
  values : Array (List Nat)

-- One constructor containing a fixed number of fields of one enum.
-- The order of the enum declaration defines le.
private def domain (lib : File) (s : Signature) : E Domain := do
  let .call ty [] := s.input | throw "expected closed input"
  unless s.input == s.output do throw "expected an endomorphism"
  let some dt := lib.types.find? (·.name == ty) | throw "unknown row"
  let [.call ctor fields] := dt.ctors | throw "expected a single constructor"
  let .call key [] :: _ := fields | throw "expected nonempty row"
  unless dt.params.isEmpty && fields.all (· == .call key []) do throw "expected homogeneous row"
  let some en := lib.types.find? (·.name == key) | throw "unknown enumeration"
  unless en.params.isEmpty && en.ctors.all (fun | .call _ xs => xs.isEmpty) do
    throw "expected finite enumeration"
  let names := en.ctors.map fun | .call name _ => name
  if fields.length > 16 || names.length ^ fields.length > 256 then
    throw "unresolved: finite domain budget exceeded"
  let mut rows := [[]]
  for _ in fields do
    rows := rows.flatMap fun row => (List.range names.length).map (·::row)
  let texts := rows.map fun row =>
    ctor ++ "(" ++ String.intercalate ", " (row.map fun i => names[i]!) ++ ")"
  return ⟨texts.toArray,rows.toArray⟩

structure Rule where
  name : String
  table : Array Nat
  preserves : Bool

structure Task where
  target : Target
  project : Project
  dom : Domain
  rules : List Rule

def Task.lib (t : Task) := t.project.source.file

def readLibrary (dir : System.FilePath) : IO (E Project) := do
  let spec ← IO.FS.readFile (dir / "Spec.yuta")
  let impl ← IO.FS.readFile (dir / "Impl.yuta")
  let proof ← IO.FS.readFile (dir / "Proof.yuta")
  return UK35.Bridge.verify spec impl (some proof)

def run (p : Project) (name input : String) : E String := do
  (← UK4.prepare p name).invoke input

def transition (d : Domain) (p : Project) (name : String) : E Rule := do
  let op ← UK4.prepare p name
  let mut table := #[]
  let mut ok := true
  for i in [:d.texts.size] do
    let output ← op.invoke d.texts[i]!
    let j := d.texts.idxOf output
    if j >= d.values.size then throw "result outside finite domain"
    table := table.push j
    if d.values[i]!.mergeSort != d.values[j]!.mergeSort then ok := false
  return ⟨name,table,ok⟩

def prepare (src : String) (library : E Project) : E Task := do
  let t ← (ws *> targetP <* eof).run src
  let p ← library
  let lib := p.source.file
  unless t.source == lib.spec do throw "wrong component library"
  if t.laws.isEmpty then throw "missing obligations"
  unique "law" (t.laws.map Prod.fst)
  let dom ← domain lib t.sig
  let width := dom.values[0]!.length
  for (_,claim) in t.laws do
    if let .le i j := claim then
      unless i < width && j < width do throw "position outside row"
  let applicable := lib.signatures.filter fun s =>
    s.input == t.sig.input && s.output == t.sig.output
  let rules ← applicable.mapM fun s => transition dom p s.fn
  return ⟨t,p,dom,rules⟩

def Task.conserve (t : Task) := t.target.laws.any (·.2 == .permutation)

def ordered (t : Task) (i : Nat) := t.target.laws.all fun
  | (_, .permutation) => true
  | (_, .le a b) => decide (t.dom.values[i]![a]! ≤ t.dom.values[i]![b]!)

def proofP (t : Target) (provider : String) : Parser (List (String × Nat)) := do
  kw "Proof"
  let _ ← nameP
  sym ":"
  kw "Spec"
  sym "."
  unless (← nameP) == t.owner do fail "wrong specification"
  kw "for"
  kw "Impl"
  sym "."
  unless (← nameP) == provider do fail "wrong provider"
  sym "{"
  kw "fn"
  unless (← nameP) == t.sig.fn do fail "wrong derivation"
  sym "{"
  let steps ← many (do
    kw "apply"
    let name ← nameP
    sym "("
    let count ← natP
    sym ")"
    sym ";"
    pure (name,count))
  kw "discharge"
  unless (← args nameP) == t.laws.map Prod.fst do fail "wrong obligations"
  sym ";"
  sym "}"
  sym "}"
  return steps.toList

-- For each original input the receiver, independently of the proposed
-- trace, defines a finite subset of legal results. Check membership of
-- the actual linked UK2 application, with a witness selected by the trace.
private def certify (t : Task) (steps : List (String × Nat)) (trace : List Nat) : E Unit := do
  let p := t.project
  let k ← key t.lib.spec p.source.families t.target.sig.input
  let a := UK2.Bridge.ty k
  let values ← t.dom.texts.toList.mapM fun s => do
    UK35.Pipeline.encode [] 256 k (← (ws *> nodeP <* eof).run s)
  unless trace.length == values.length && !values.isEmpty do throw "coverage"
  let chain := steps.map Prod.fst
  let call := chain.foldl (fun x n => UK2.Expr.app (.global n) x) (UK2.Expr.var 0)
  let frame : UK2.Ctx := [⟨UK2.lin,a⟩]
  discard <| UK35.solvePart p.env ⟨frame,a⟩ call
  let outputs := (List.range values.length).filter (ordered t)
  for ((x,i),j) in values.zipIdx.zip trace do
    let permitted := outputs.filter fun r =>
      !t.conserve || t.dom.values[i]!.mergeSort == t.dom.values[r]!.mergeSort
    let rows ← permitted.mapM fun r => do
      let some y := values[r]? | throw "result index"
      return UK2.Row.mk [] [y]
    let d ← UK2.declare p.env "$allowed" ⟨[a],rows⟩
    let lhs := UK2.subst [x] call
    let some y := values[j]? | throw "result index"
    let some _ ← UK35.Pipeline.compareLaw d [] a lhs y | throw "linked expression mismatch"
    let q := UK2.Expr.fam "$allowed" [UK2.expanded d lhs]
    discard <| UK35.solvePart d ⟨[],q⟩ (.intro "$allowed" (permitted.idxOf j) [])

def verify (t : Task) (impl proof : String) : E Project := do
  let s := t.target
  let f ← (ws *> Laws.implP ⟨s.owner,[],[s.sig],[]⟩ <* eof).run impl
  unless f.internalSigs.isEmpty do throw "internal declarations unsupported in this mode"
  let [⟨fn,arg,.calls expr⟩] := f.definitions | throw "expected one composite"
  unless fn == s.sig.fn do throw "wrong entry"
  let steps ← (ws *> proofP s f.impl <* eof).run proof
  let mut term := Node.call arg []
  -- Keep the input/output correspondence, even though the search may
  -- quotient by image. Check each transition on the actual linked path.
  let mut trace := List.range t.dom.values.size
  for (name,count) in steps do
    let some r := t.rules.find? (·.name == name) | throw s!"unknown rule {name}"
    if t.conserve && !r.preserves then throw s!"{name} fails local permutation"
    term := .call name [term]
    trace := trace.map fun i => r.table[i]!
    unless trace.eraseDups.length == count do throw "wrong image size"
  unless term == expr do throw "derivation and implementation disagree"
  let linked ← t.project.link s.sig arg (← Rows.calls arg expr)
  let actual ← transition t.dom linked fn
  unless actual.table.toList == trace do throw "composition disagrees with execution"
  if t.conserve && !actual.preserves then throw "permutation failed"
  unless trace.all (ordered t) do throw "ordering failed"
  certify t steps trace
  return linked

end YutaLang.Replay

namespace YutaLang.Replay.Semantics

-- Generic justification of the search quotient. A fixed continuation
-- observes only the current value. A predicate on the original AND final
-- values would not satisfy this premise.
def imageOf {A B : Type} (f : A → B) (y : B) := ∃ x, f x = y

theorem sameContinuations {A B C : Type} (f g : A → B)
    (h : ∀ y, imageOf f y ↔ imageOf g y) (k : B → C) (goal : C → Prop) :
    (∀ x, goal (k (f x))) ↔ (∀ x, goal (k (g x))) := by
  constructor
  · intro ok x
    obtain ⟨a,e⟩ := (h (g x)).mpr ⟨x,rfl⟩
    rw [← e]
    exact ok a
  · intro ok x
    obtain ⟨a,e⟩ := (h (f x)).mp ⟨x,rfl⟩
    rw [← e]
    exact ok a

-- Input-sensitive invariants can be factored out when every rule
-- preserves the same observation, such as the multiset of elements.
theorem preserveChain {A B : Type} (obs : A → B) (rules : List (A → A))
    (localLaw : ∀ f ∈ rules, ∀ x, obs (f x) = obs x) (x : A) :
    obs (rules.foldl (fun a f => f a) x) = obs x := by
  induction rules generalizing x with
  | nil => rfl
  | cons f fs ih =>
    rw [List.foldl_cons,ih (fun g hg => localLaw g (List.mem_cons_of_mem _ hg))]
    exact localLaw f (by simp) x

theorem imageInsufficient :
    (∀ y, imageOf (id : Bool → Bool) y ↔ imageOf Bool.not y) ∧
    ¬ (∀ x : Bool, (!x) = x) := by
  constructor
  · intro y
    exact ⟨fun _ => ⟨!y,by simp⟩,fun _ => ⟨y,rfl⟩⟩
  · intro h
    have := h true
    contradiction

end YutaLang.Replay.Semantics
